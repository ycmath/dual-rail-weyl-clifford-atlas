#!/usr/bin/env python3
"""Replay 1 -- H^2(V4;F2) central-extension classification, exact all-m
twisted-tower connecting cocycle c_WC(g,h) = y(g)x(h), and the positive
combinatorial/Weyl-Clifford substrate dictionary (resolving Release #10
Section 9).

Python standard library only; exact integer and F2 arithmetic; ASCII output.
"""

import sys

ELEMENTS = [0, 1, 2, 3]
NAME = {0: "1", 1: "P", 2: "s", 3: "sP"}

D4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
D4_NAME = {(0, 0): "UNK", (1, 0): "TRU", (0, 1): "FAL", (1, 1): "CON"}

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


def gmul(g, h):
    return g ^ h


def x_char(g):
    return g & 1


def y_char(g):
    return (g >> 1) & 1


def chi(g):
    return x_char(g) ^ y_char(g)


# ---------------------------------------------------------------------------
# F2 bar complex on V4 (unnormalized, matching Release #10 replay_twisted_tower)
# ---------------------------------------------------------------------------

def idx2(g, h):
    return g * 4 + h


def idx3(g, h, k):
    return (g * 4 + h) * 4 + k


def pack2(fn):
    out = 0
    for g in ELEMENTS:
        for h in ELEMENTS:
            if fn(g, h) & 1:
                out |= 1 << idx2(g, h)
    return out


def eval2(bits, g, h):
    return (bits >> idx2(g, h)) & 1


def delta1(bits1):
    f = [(bits1 >> g) & 1 for g in ELEMENTS]
    return pack2(lambda g, h: f[g] ^ f[h] ^ f[gmul(g, h)])


def delta2(bits2):
    out = 0
    for g in ELEMENTS:
        for h in ELEMENTS:
            for k in ELEMENTS:
                v = (eval2(bits2, h, k)
                     ^ eval2(bits2, gmul(g, h), k)
                     ^ eval2(bits2, g, gmul(h, k))
                     ^ eval2(bits2, g, h))
                if v & 1:
                    out |= 1 << idx3(g, h, k)
    return out


def f2_basis(vecs):
    basis = []
    for v in vecs:
        w = v
        for p, b in basis:
            if (w >> p) & 1:
                w ^= b
        if w:
            basis.append((w.bit_length() - 1, w))
            basis.sort(key=lambda t: -t[0])
    return basis


def f2_in_span(v, basis):
    w = v
    for p, b in basis:
        if (w >> p) & 1:
            w ^= b
    return w == 0


B2_ALL = [delta1(b1) for b1 in range(16)]
B2_BASIS = f2_basis(B2_ALL)

CUP_XX = pack2(lambda g, h: x_char(g) & x_char(h))
CUP_YY = pack2(lambda g, h: y_char(g) & y_char(h))
CUP_XY = pack2(lambda g, h: x_char(g) & y_char(h))
C_WC = pack2(lambda g, h: y_char(g) & x_char(h))


def sq_inv(bits2, g):
    return eval2(bits2, g, g) ^ eval2(bits2, 0, 0)


def comm_inv(bits2, g, h):
    return eval2(bits2, g, h) ^ eval2(bits2, h, g)


def res_sig(bits2):
    return (sq_inv(bits2, 1), sq_inv(bits2, 2), sq_inv(bits2, 3))


def classify_ext_group(bits2):
    """Build the 8-element central extension F2 x_c V4 and classify up to iso."""
    elems = [(z, g) for z in (0, 1) for g in ELEMENTS]
    z0 = eval2(bits2, 0, 0)
    ident = (z0, 0)

    def mul_ext(u, v):
        return (u[0] ^ v[0] ^ eval2(bits2, u[1], v[1]), gmul(u[1], v[1]))

    abelian = all(mul_ext(u, v) == mul_ext(v, u) for u in elems for v in elems)
    order4_count = 0
    for u in elems:
        u2 = mul_ext(u, u)
        u4 = mul_ext(u2, u2)
        assert u4 == ident
        if u2 != ident:
            order4_count += 1
    if abelian and order4_count == 0:
        return "C2^3", abelian, order4_count
    if abelian and order4_count == 4:
        return "C4 x C2", abelian, order4_count
    if (not abelian) and order4_count == 2:
        return "D8", abelian, order4_count
    if (not abelian) and order4_count == 6:
        return "Q8", abelian, order4_count
    return "UNKNOWN", abelian, order4_count


def section_h2_classification():
    rule("Section 1. Complete classification of H^2(V4;F2) central extensions")
    check("all 4 standard cochains (x^2, y^2, x*y, c_WC = y*x) are 2-cocycles",
          all(delta2(c) == 0 for c in (CUP_XX, CUP_YY, CUP_XY, C_WC)))
    check("dim B^2(V4;F2) = 2 (unnormalized, |B^2|=4) and |B^2_norm| = 2",
          len(B2_BASIS) == 2 and len(set(delta1(b1) for b1 in range(16) if (b1 & 1) == 0)) == 2)

    inv_ok = True
    for b2 in B2_ALL:
        for g in ELEMENTS:
            if sq_inv(b2, g) != 0:
                inv_ok = False
            for h in ELEMENTS:
                if comm_inv(b2, g, h) != 0:
                    inv_ok = False
    check("sq_c(g) and comm_c(g,h) vanish on all 16 1-cochain coboundaries (4 distinct B^2)", inv_ok)

    # Check polarization on ALL 2^16 cochains that lie in Z^2
    z2_list = [bits for bits in range(1 << 16) if delta2(bits) == 0]
    check("exhaustive bar Z^2 count: |Z^2| = 32 (dim Z^2 = 5, dim H^2 = 5 - 2 = 3)",
          len(z2_list) == 32)
    pol_ok = all(
        sq_inv(c, gmul(g, h)) == (sq_inv(c, g) ^ sq_inv(c, h) ^ comm_inv(c, g, h))
        for c in z2_list for g in ELEMENTS for h in ELEMENTS
    )
    check("polarization sq_c(gh) = sq_c(g) + sq_c(h) + comm_c(g,h) holds on all 32 cocycles",
          pol_ok)

    print("")
    print("  (a,b,c) in <x^2, xy, y^2> | res_sig (P,s,sP) | comm(P,s) | group    | ord-4")
    print("  --------------------------+------------------+-----------+----------+------")
    seen_sigs = set()
    iso_counts = {"C2^3": 0, "C4 x C2": 0, "D8": 0, "Q8": 0}
    for a in (0, 1):
        for b in (0, 1):
            for d in (0, 1):
                rep = (CUP_XX if a else 0) ^ (CUP_XY if b else 0) ^ (CUP_YY if d else 0)
                sig = res_sig(rep)
                cm = comm_inv(rep, 1, 2)
                gname, _, o4 = classify_ext_group(rep)
                seen_sigs.add(sig)
                if gname in iso_counts:
                    iso_counts[gname] += 1
                print("        (%d, %d, %d)           |    (%d, %d, %d)     |     %d     | %-8s |  %d"
                      % (a, b, d, sig[0], sig[1], sig[2], cm, gname, o4))

    print("")
    check("restriction signature H^2(V4;F2) -> F2^3 is a bijection (8 distinct triples)",
          len(seen_sigs) == 8)
    check("8 classes split into 1 C2^3 + 3 (C4 x C2) [abelian] + 3 D8 + 1 Q8 [non-abelian]",
          iso_counts == {"C2^3": 1, "C4 x C2": 3, "D8": 3, "Q8": 1})
    check("c_WC = y*x and x*y differ by exact coboundary delta^1(1_{sP})",
          (C_WC ^ CUP_XY) == delta1(1 << 3))
    check("c_WC classifies D8 with res_sig = (0,0,1), while beta(chi) = x^2+y^2 has (1,1,0)",
          classify_ext_group(C_WC)[0] == "D8"
          and res_sig(C_WC) == (0, 0, 1)
          and res_sig(CUP_XX ^ CUP_YY) == (1, 1, 0))
    check("[c_WC] lies strictly outside im(beta) = <x^2, y^2> (no abelian representative)",
          all(not f2_in_span(C_WC ^ (CUP_XX if a else 0) ^ (CUP_YY if d else 0), B2_BASIS)
              for a in (0, 1) for d in (0, 1)))


# ---------------------------------------------------------------------------
# Section 2: Pointwise identity of twisted connecting cocycle with c_WC (m = 1..8)
# ---------------------------------------------------------------------------

def section_all_m_connecting():
    rule("Section 2. Pointwise connecting identity delta_m(d_m) == c_WC, m = 1..8")
    ok_pointwise = True
    ok_e = True
    for m in range(1, 9):
        p = 1 << (m - 1)
        n2 = 1 << (m + 1)
        div = 1 << m
        d_lift = [p * x_char(g) for g in ELEMENTS]
        e_lift = [chi(g) for g in ELEMENTS]
        for g in ELEMENTS:
            for h in ELEMENTS:
                act_d = (-d_lift[h]) % n2 if chi(g) else d_lift[h] % n2
                raw_d = (d_lift[g] + act_d - d_lift[gmul(g, h)]) % n2
                if raw_d != div * (y_char(g) & x_char(h)):
                    ok_pointwise = False
                act_e = (-e_lift[h]) % n2 if chi(g) else e_lift[h] % n2
                raw_e = (e_lift[g] + act_e - e_lift[gmul(g, h)]) % n2
                if raw_e != 0:
                    ok_e = False
    check("lifted coboundary of d_m equals 2^m * y(g)*x(h) pointwise on all 16 pairs (m=1..8)",
          ok_pointwise)
    check("lifted coboundary of e_m equals 0 pointwise on all 16 pairs (m=1..8)",
          ok_e)

    # Also verify closed-form all-m H^1(V4; Z/2^m_chi) cocycle decomposition (m = 1..5)
    ok_h1_decomp = True
    for m in range(1, 6):
        p = 1 << (m - 1)
        mod = 2 * p
        z1_count = 0
        for fP in range(mod):
            for fS in range(mod):
                for fSP in range(mod):
                    f = [0, fP, fS, fSP]
                    is_coc = True
                    for g in ELEMENTS:
                        for h in ELEMENTS:
                            act = (-f[h]) % mod if chi(g) else f[h] % mod
                            if (f[g] + act - f[gmul(g, h)]) % mod != 0:
                                is_coc = False
                                break
                        if not is_coc:
                            break
                    if is_coc:
                        z1_count += 1
                        ce = 1 if (fS % 2 == 1) else 0
                        cd = 1 if (fSP == p) else 0
                        k = fS // 2
                        c = 0 if k == 0 else (p - k)
                        for g in ELEMENTS:
                            act_c = (-c) % mod if chi(g) else c % mod
                            cob_g = (act_c - c) % mod
                            e_g = 1 if chi(g) else 0
                            d_g = p if x_char(g) else 0
                            if f[g] != (ce * e_g + cd * d_g + cob_g) % mod:
                                ok_h1_decomp = False
        if z1_count != (1 << (m + 1)):
            ok_h1_decomp = False
    check("closed-form twisted H^1 decomposition ce*e_m + cd*d_m + delta^0(c) holds on all Z^1 (m=1..5)",
          ok_h1_decomp)

    ok_order2 = True
    ok_unique = True
    for m in range(1, 6):
        p = 1 << (m - 1)
        mod = 2 * p
        c_ord = p - 1
        for g in ELEMENTS:
            act_c = (-c_ord) % mod if chi(g) else c_ord % mod
            cob_g = (act_c - c_ord) % mod
            e_g = 1 if chi(g) else 0
            d_g = p if x_char(g) else 0
            if (2 * e_g) % mod != cob_g or (2 * d_g) % mod != 0:
                ok_order2 = False
        seen_vecs = set()
        for ce in (0, 1):
            for cd in (0, 1):
                for c in range(p):
                    vec = tuple(
                        (
                            ce * (1 if chi(g) else 0)
                            + cd * (p if x_char(g) else 0)
                            + (((-c) % mod if chi(g) else c % mod) - c)
                        ) % mod
                        for g in ELEMENTS
                    )
                    seen_vecs.add(vec)
        if len(seen_vecs) != 4 * p:
            ok_unique = False
    check("exponent-2 relations 2*e_m = delta^0(p-1) and 2*d_m = 0 mod 2p hold (m=1..5)", ok_order2)
    check("uniqueness of (ce, cd, c mod p) on {0,1}^2 x Z/p gives 4p distinct cocycles (m=1..5)",
          ok_unique)


# ---------------------------------------------------------------------------
# Section 3: Exact 2x2 integer matrix dictionary (Projectors, Walsh, D8, MUOFI)
# ---------------------------------------------------------------------------

def mmul(A, B):
    return (
        A[0] * B[0] + A[1] * B[2],
        A[0] * B[1] + A[1] * B[3],
        A[2] * B[0] + A[3] * B[2],
        A[2] * B[1] + A[3] * B[3],
    )


def madd(A, B):
    return tuple(a + b for a, b in zip(A, B))


def msub(A, B):
    return tuple(a - b for a, b in zip(A, B))


def mscale(s, A):
    return tuple(s * a for a in A)


def mfrob(A, B):
    return sum(a * b for a, b in zip(A, B))


I2 = (1, 0, 0, 1)
X1 = (0, 1, 1, 0)
Z1 = (1, 0, 0, -1)
H2U = (1, 1, 1, -1)


def proj_of(u):
    return (u[0], 0, 0, u[1])


def walsh_of(u):
    return msub(I2, mscale(2, proj_of(u)))


def rho_wc(g):
    if g == 0:
        return I2
    if g == 1:
        return X1
    if g == 2:
        return Z1
    return mmul(X1, Z1)


def section_substrate_dictionary():
    rule("Section 3. Combinatorial projector lattice, Walsh reflection, and D8 lift")
    ok_meet = all(
        mmul(proj_of(u), proj_of(v)) == proj_of((u[0] & v[0], u[1] & v[1]))
        for u in D4 for v in D4
    )
    ok_join = all(
        msub(madd(proj_of(u), proj_of(v)), mmul(proj_of(u), proj_of(v)))
        == proj_of((u[0] | v[0], u[1] | v[1]))
        for u in D4 for v in D4
    )
    ok_sigma = all(msub(I2, proj_of(u)) == proj_of((1 - u[0], 1 - u[1])) for u in D4)
    ok_p = all(mmul(X1, mmul(proj_of(u), X1)) == proj_of((u[1], u[0])) for u in D4)
    check("projector product = meet_k, inclusion-exclusion = join_k on D4", ok_meet and ok_join)
    check("I_2 - P_u = sigma(u) and X_1 P_u X_1 = P(u) on D4", ok_sigma and ok_p)

    ok_walsh = (
        walsh_of((0, 0)) == I2
        and walsh_of((1, 1)) == mscale(-1, I2)
        and walsh_of((0, 1)) == Z1
        and walsh_of((1, 0)) == mscale(-1, Z1)
        and mmul(X1, mmul(Z1, X1)) == mscale(-1, Z1)
    )
    check("Walsh dualization maps {UNK,CON} -> {+-I_2} and {FAL,TRU} -> {+-Z_1}", ok_walsh)

    ok_factor = all(
        mmul(rho_wc(g), rho_wc(h))
        == mscale(-1 if (y_char(g) & x_char(h)) else 1, rho_wc(gmul(g, h)))
        for g in ELEMENTS for h in ELEMENTS
    )
    check("rho_WC(g) * rho_WC(h) = (-1)^{c_WC(g,h)} rho_WC(gh) across all 16 pairs",
          ok_factor)

    gammas = [mmul(H2U, rho_wc(g)) for g in ELEMENTS]
    ok_orth = all(
        mfrob(gammas[g], gammas[h]) == (4 if g == h else 0)
        for g in ELEMENTS for h in ELEMENTS
    )
    ok_flat = all(all(v * v == 1 for v in G) for G in gammas)
    check("1-pair MUOFI basis Gamma_g = H_2u * rho_WC(g): <Gamma_g, Gamma_h>_F = 4*delta_{gh}, entries +-1",
          ok_orth and ok_flat)

    # Test exact reconstruction on all 81 matrices in {-1, 0, 1}^{2x2}
    ok_rec = True
    for a00 in (-1, 0, 1):
        for a01 in (-1, 0, 1):
            for a10 in (-1, 0, 1):
                for a11 in (-1, 0, 1):
                    M = (a00, a01, a10, a11)
                    rec = (0, 0, 0, 0)
                    for G in gammas:
                        rec = madd(rec, mscale(mfrob(G, M), G))
                    if rec != mscale(4, M):
                        ok_rec = False
    check("exact reconstruction sum_g <Gamma_g, M>_F Gamma_g = 4*M on all 81 ternary 2x2 matrices",
          ok_rec)

    # Verify chi_sigma-corrected Walsh equivariance R_{g.u} = (-1)^{y(g)} rho_WC(g) R_u rho_WC(g)^T
    def act_d4(g, u):
        if g == 0:
            return u
        if g == 1:
            return (u[1], u[0])
        if g == 2:
            return (1 - u[0], 1 - u[1])
        return (1 - u[1], 1 - u[0])

    def mtrans(A):
        return (A[0], A[2], A[1], A[3])

    ok_equiv = True
    for s in (1, -1):
        for g in ELEMENTS:
            Rg = mscale(s, rho_wc(g))
            sgn = -1 if y_char(g) else 1
            for u in D4:
                lhs = walsh_of(act_d4(g, u))
                rhs = mscale(sgn, mmul(Rg, mmul(walsh_of(u), mtrans(Rg))))
                if lhs != rhs:
                    ok_equiv = False
    ok_idem = [
        (s, g) for s in (1, -1) for g in ELEMENTS
        if mmul(mscale(s, rho_wc(g)), mscale(s, rho_wc(g))) == mscale(s, rho_wc(g))
    ] == [(1, 0)]
    check("chi_sigma-corrected Walsh equivariance R_{g.u} = (-1)^{y(g)} A R_u A^T on V4 x D4 & D8",
          ok_equiv and ok_idem)


def main():
    print("=" * 72)
    print("REPLAY 1 -- H^2(V4;F2) CLASSIFICATION, ALL-M C_WC, & SUBSTRATE BRIDGE")
    print("=" * 72)
    section_h2_classification()
    section_all_m_connecting()
    section_substrate_dictionary()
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
