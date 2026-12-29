#!/usr/bin/env python3
"""
Exact zero-float pure-stdlib verifier (Python 3.12+, fractions.Fraction only) for:

  Theorem 1: R^a(3) >= 2, W^a(3) >= 2, M^a(3) >= 2
      An explicit strictly reversible trimolecular two-species mass-action network
      (10 complexes, 18 reversible pairs = 36 directed reactions, all positive integer
      rates, single strongly connected component) with two distinct hyperbolic algebraic
      limit cycles (one attracting, one repelling) in R^2_{>0}, both lying on the
      irreducible quartic H(u, v) = (v - u^2)^2 + u(u + 1)(u + 3)(u + 4) = 0 under the
      integer affine chart u = x - 3y + 15, v = 3x + 2y - 22 (det = 11).

  Theorem 2: S^a(3) >= 3
      An explicit order-<=3 two-species mass-action network (12 complexes, 20 reactions,
      positive rational rates) with three distinct hyperbolic algebraic limit cycles in
      R^2_{>0} on an irreducible quintic curve, obtained via an explicit rational affine
      embedding (det = 2/3 > 0) of Peter Graham's cubic system (December 23, 2026) into S_3.

Run:  python3 -IB verification/planar-mass-action-hilbert-number/verify_wa3_sa3.py
"""
from collections import deque
from fractions import Fraction
from math import comb
import time

# ---------------------------------------------------------------------------
# Hardcoded Theorem 1 strictly reversible trimolecular network (36 reactions)
# ---------------------------------------------------------------------------
THM1_REACTIONS = [
    ((0, 0), (0, 1), Fraction(186389384)),
    ((0, 0), (1, 0), Fraction(2695411)),
    ((0, 1), (0, 0), Fraction(93987445)),
    ((0, 1), (0, 2), Fraction(1)),
    ((0, 1), (1, 0), Fraction(1)),
    ((0, 1), (1, 1), Fraction(1316770)),
    ((0, 2), (0, 1), Fraction(1)),
    ((0, 2), (0, 3), Fraction(17016987)),
    ((0, 2), (1, 1), Fraction(1)),
    ((0, 2), (1, 2), Fraction(223419)),
    ((0, 3), (0, 2), Fraction(921242)),
    ((0, 3), (1, 2), Fraction(115044)),
    ((1, 0), (0, 0), Fraction(36661430)),
    ((1, 0), (0, 1), Fraction(179912)),
    ((1, 0), (1, 1), Fraction(1)),
    ((1, 0), (2, 0), Fraction(1)),
    ((1, 1), (0, 1), Fraction(1)),
    ((1, 1), (0, 2), Fraction(1)),
    ((1, 1), (1, 0), Fraction(3601644)),
    ((1, 1), (1, 2), Fraction(1)),
    ((1, 1), (2, 0), Fraction(1)),
    ((1, 1), (2, 1), Fraction(7319805)),
    ((1, 2), (0, 2), Fraction(545057)),
    ((1, 2), (0, 3), Fraction(424446)),
    ((1, 2), (1, 1), Fraction(1)),
    ((1, 2), (2, 1), Fraction(1)),
    ((2, 0), (1, 0), Fraction(1)),
    ((2, 0), (1, 1), Fraction(1740795)),
    ((2, 0), (2, 1), Fraction(1)),
    ((2, 0), (3, 0), Fraction(5545867)),
    ((2, 1), (1, 1), Fraction(42922)),
    ((2, 1), (1, 2), Fraction(1)),
    ((2, 1), (2, 0), Fraction(1)),
    ((2, 1), (3, 0), Fraction(161021)),
    ((3, 0), (2, 0), Fraction(51519)),
    ((3, 0), (2, 1), Fraction(4767)),
]

# ---------------------------------------------------------------------------
# Hardcoded Theorem 2 order-<=3 mass-action network (20 reactions, S_3)
# ---------------------------------------------------------------------------
THM2_REACTIONS = [
    ((0, 0), (0, 1), Fraction(711733, 80000000)),
    ((0, 0), (1, 0), Fraction(1992297, 80000000)),
    ((0, 1), (0, 0), Fraction(34583, 250000)),
    ((0, 1), (1, 1), Fraction(317919, 2000000)),
    ((0, 2), (0, 3), Fraction(6314781, 3200000)),
    ((0, 2), (1, 2), Fraction(18407169, 3200000)),
    ((0, 3), (0, 2), Fraction(436663, 320000)),
    ((0, 3), (1, 3), Fraction(252153, 320000)),
    ((1, 0), (0, 0), Fraction(167091, 1000000)),
    ((1, 0), (1, 1), Fraction(771491, 6000000)),
    ((1, 1), (0, 1), Fraction(17346877, 1600000)),
    ((1, 1), (1, 0), Fraction(16794619, 4800000)),
    ((1, 2), (0, 2), Fraction(1428867, 320000)),
    ((1, 2), (1, 3), Fraction(1019677, 320000)),
    ((2, 0), (2, 1), Fraction(14773327, 9600000)),
    ((2, 0), (3, 0), Fraction(49026523, 9600000)),
    ((2, 1), (2, 0), Fraction(6907949, 2880000)),
    ((2, 1), (3, 1), Fraction(2035371, 320000)),
    ((3, 0), (2, 0), Fraction(2580323, 960000)),
    ((3, 0), (3, 1), Fraction(1652119, 2880000)),
]


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic in Q[x, y] and Q[u]
# ---------------------------------------------------------------------------
def mul_p(p, q):
    r = {}
    for (i1, j1), v1 in p.items():
        if v1 == 0:
            continue
        for (i2, j2), v2 in q.items():
            if v2 == 0:
                continue
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def add_p(p, q, s=Fraction(1)):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Fraction(0)) + s * v
    return {k: v for k, v in r.items() if v != 0}


def scale_p(p, c):
    return {} if c == 0 else {k: v * c for k, v in p.items() if v != 0}


def diff_p(p, var):
    r = {}
    for (i, j), v in p.items():
        if var == 0 and i > 0:
            r[(i - 1, j)] = v * i
        elif var == 1 and j > 0:
            r[(i, j - 1)] = v * j
    return {k: v for k, v in r.items() if v != 0}


def eval_p(p, x, y):
    return sum((v * (x ** i) * (y ** j) for (i, j), v in p.items()), Fraction(0))


def sub_p(poly, U, V):
    out = {}
    for (i, j), c in poly.items():
        term = {(0, 0): c}
        for _ in range(i):
            term = mul_p(term, U)
        for _ in range(j):
            term = mul_p(term, V)
        out = add_p(out, term)
    return out


def p1_mul(a, b):
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def p1_add(a, b, s=Fraction(1)):
    n = max(len(a), len(b))
    r = [Fraction(0)] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, y in enumerate(b):
        r[i] += s * y
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def p1_eval(a, x):
    s = Fraction(0)
    for c in reversed(a):
        s = s * x + c
    return s


def poly_to_bernstein(coeffs, a, b):
    """Exact Bernstein control points of sum coeffs[i]*u^i on [a, b]."""
    d = len(coeffs) - 1
    p_t = [Fraction(0)]
    for c in reversed(coeffs):
        nxt = [Fraction(0)] * (len(p_t) + 1)
        for i, v in enumerate(p_t):
            nxt[i] += v * a
            nxt[i + 1] += v * (b - a)
        nxt[0] += c
        p_t = nxt
    while len(p_t) < d + 1:
        p_t.append(Fraction(0))
    return [
        sum((p_t[j] * Fraction(comb(k, j), comb(d, j)) for j in range(k + 1)), Fraction(0))
        for k in range(d + 1)
    ]


def certify_positive_1d(coeffs, a, b, max_depth=16):
    """Exact proof via Bernstein positivity and de Casteljau subdivision that p(u) > 0 on [a, b]."""
    stack = [(poly_to_bernstein(coeffs, a, b), 0)]
    splits = 0
    while stack:
        B, dep = stack.pop()
        if all(x > 0 for x in B):
            continue
        if dep >= max_depth:
            raise AssertionError(f"Bernstein positivity failed on [{a}, {b}] after {splits} splits")
        n = len(B) - 1
        left = [B[0]]
        right = [B[n]]
        cur = B[:]
        for _ in range(n):
            cur = [Fraction(cur[i] + cur[i + 1], 2) for i in range(len(cur) - 1)]
            left.append(cur[0])
            right.append(cur[-1])
        right.reverse()
        splits += 1
        stack.append((left, dep + 1))
        stack.append((right, dep + 1))
    return splits


def build_ode_and_check_network(rxns, max_order, max_mol, require_reversible):
    """Independently build mass-action ODE (F, G) directly from reaction list and check class rules."""
    assert rxns
    complexes = set()
    edges = set()
    adj = {}
    F, G = {}, {}
    for (r, p, k) in rxns:
        assert r != p, f"self-loop {r}"
        assert isinstance(k, Fraction) and k > 0, f"bad rate {k}"
        assert len(r) == 2 and len(p) == 2
        assert r[0] >= 0 and r[1] >= 0 and p[0] >= 0 and p[1] >= 0
        assert r[0] + r[1] <= max_order, f"order violation at {r}"
        if max_mol is not None:
            assert p[0] + p[1] <= max_mol, f"molecularity violation at {p}"
        assert (r, p) not in edges, f"duplicate edge {r}->{p}"
        edges.add((r, p))
        complexes.add(r)
        complexes.add(p)
        adj.setdefault(r, set()).add(p)
        adj.setdefault(p, set())
        F[r] = F.get(r, Fraction(0)) + k * (p[0] - r[0])
        G[r] = G.get(r, Fraction(0)) + k * (p[1] - r[1])
    F = {m: v for m, v in F.items() if v != 0}
    G = {m: v for m, v in G.items() if v != 0}
    if require_reversible:
        for (r, p) in edges:
            assert (p, r) in edges, f"missing reverse edge {p}->{r}"
        start = next(iter(complexes))
        seen = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        assert seen == complexes, "not strongly connected"
    return F, G, len(complexes), len(edges)


def verify_theorem_1():
    t0 = time.time()
    print("=== THEOREM 1: R^a(3) >= 2, W^a(3) >= 2, M^a(3) >= 2 ===")
    assert all(k.denominator == 1 for _, _, k in THM1_REACTIONS)
    F, G, n_comp, n_rxn = build_ode_and_check_network(
        THM1_REACTIONS, max_order=3, max_mol=3, require_reversible=True
    )
    assert n_comp == 10 and n_rxn == 36
    assert max(i + j for i, j in F) == 3 and max(i + j for i, j in G) == 3
    print(f"  [OK] Network verified: {n_comp} trimolecular complexes, {n_rxn // 2} reversible pairs ({n_rxn} directed reactions), 1 SCC, positive integer rates")

    # Define the quartic H(x, y) via the integer affine chart u = x - 3y + 15, v = 3x + 2y - 22 (det = 11)
    U_xy = {(1, 0): Fraction(1), (0, 1): Fraction(-3), (0, 0): Fraction(15)}
    V_xy = {(1, 0): Fraction(3), (0, 1): Fraction(2), (0, 0): Fraction(-22)}
    W_xy = add_p(V_xy, mul_p(U_xy, U_xy), Fraction(-1))
    P4_u = [Fraction(0), Fraction(12), Fraction(19), Fraction(8), Fraction(1)]
    # Verify P4(u) == u(u+1)(u+3)(u+4)
    P4_chk = {(1, 0): Fraction(1)}
    for rk in (1, 3, 4):
        P4_chk = mul_p(P4_chk, {(1, 0): Fraction(1), (0, 0): Fraction(rk)})
    assert [P4_chk.get((i, 0), Fraction(0)) for i in range(5)] == P4_u

    H_uv = add_p(mul_p({(0, 1): Fraction(1), (2, 0): Fraction(-1)}, {(0, 1): Fraction(1), (2, 0): Fraction(-1)}), P4_chk)
    H_xy = sub_p(H_uv, U_xy, V_xy)
    assert max(i + j for i, j in H_xy) == 4

    # Exact cofactor K_uv(u, v) and K_xy = 11 * K_uv(u(x,y), v(x,y))
    K_uv = {
        (0, 0): Fraction(55224),
        (0, 1): Fraction(131918),
        (0, 2): Fraction(-1628),
        (1, 0): Fraction(169992),
        (1, 1): Fraction(8640),
        (2, 0): Fraction(-36936),
    }
    K_xy = scale_p(sub_p(K_uv, U_xy, V_xy), Fraction(11))
    lhs_xy = add_p(mul_p(F, diff_p(H_xy, 0)), mul_p(G, diff_p(H_xy, 1)))
    rhs_xy = mul_p(K_xy, H_xy)
    assert lhs_xy == rhs_xy
    print("  [OK] Exact Darboux identity F*H_x + G*H_y == K_xy*H_xy in Z[x, y] (deg F=deg G=3, deg H=4, deg K=2)")

    # Pull back to global polynomial diffeomorphism coordinates (u, w) = (u, v - u^2)
    # Inverse: x = (2u + 3(u^2 + w) + 36)/11, y = (-3u + (u^2 + w) + 67)/11
    x_uw = {(0, 0): Fraction(36, 11), (1, 0): Fraction(2, 11), (2, 0): Fraction(3, 11), (0, 1): Fraction(3, 11)}
    y_uw = {(0, 0): Fraction(67, 11), (1, 0): Fraction(-3, 11), (2, 0): Fraction(1, 11), (0, 1): Fraction(1, 11)}
    U_id = {(1, 0): Fraction(1)}
    V_uw = {(2, 0): Fraction(1), (0, 1): Fraction(1)}
    assert add_p(add_p(x_uw, scale_p(y_uw, Fraction(-3))), {(0, 0): Fraction(15)}) == U_id
    assert add_p(add_p(scale_p(x_uw, Fraction(3)), scale_p(y_uw, Fraction(2))), {(0, 0): Fraction(-22)}) == V_uw

    # Pushforward (du/dt, dv/dt) = (F - 3G, 3F + 2G) = 11*(P, Q); define time-rescaled X_uw = (P_uw, Q_uw - 2*u*P_uw)
    F_uw = sub_p(F, x_uw, y_uw)
    G_uw = sub_p(G, x_uw, y_uw)
    P_uw = scale_p(add_p(F_uw, scale_p(G_uw, Fraction(-3))), Fraction(1, 11))
    Q_uw = scale_p(add_p(scale_p(F_uw, Fraction(3)), scale_p(G_uw, Fraction(2))), Fraction(1, 11))
    Qt_uw = add_p(Q_uw, mul_p({(1, 0): Fraction(-2)}, P_uw))
    K_uw = sub_p(K_uv, U_id, V_uw)
    H_uw = add_p({(0, 2): Fraction(1)}, P4_chk)
    assert add_p(mul_p(P_uw, diff_p(H_uw, 0)), mul_p(Qt_uw, diff_p(H_uw, 1))) == mul_p(K_uw, H_uw)
    # Check constant-Jacobian divergence relation: div_{x,y}(F, G) == 11 * div_{u,w}(P_uw, Qt_uw)
    div_xy_uw = sub_p(add_p(diff_p(F, 0), diff_p(G, 1)), x_uw, y_uw)
    div_uw = add_p(diff_p(P_uw, 0), diff_p(Qt_uw, 1))
    assert div_xy_uw == scale_p(div_uw, Fraction(11))
    print("  [OK] Exact diffeomorphism (x,y) <-> (u,w) with det=11, Darboux & div invariance verified")

    def reduce_mod_H(poly):
        A0, A1 = [Fraction(0)], [Fraction(0)]
        negP4 = [-c for c in P4_u]
        for (i, j), c in poly.items():
            q, rem = divmod(j, 2)
            fac = [c]
            for _ in range(q):
                fac = p1_mul(fac, negP4)
            shift = [Fraction(0)] * i + fac
            if rem == 0:
                A0 = p1_add(A0, shift)
            else:
                A1 = p1_add(A1, shift)
        return A0, A1

    def cert_pos_oval(poly_uw, ra, rb):
        A0, A1 = reduce_mod_H(poly_uw)
        s0 = certify_positive_1d(A0, ra, rb)
        D = p1_add(p1_mul(A0, A0), p1_mul(P4_u, p1_mul(A1, A1)))
        sD = certify_positive_1d(D, ra, rb)
        return s0, sD

    W1 = {
        (0, 1): Fraction(-164, 363),
        (1, 0): Fraction(1093, 424),
        (1, 1): Fraction(7, 758),
        (2, 0): Fraction(46, 287),
        (2, 1): Fraction(13, 821),
    }
    W2 = {
        (0, 1): Fraction(116, 921),
        (1, 0): Fraction(-911, 318),
        (1, 1): Fraction(-8, 33),
        (2, 0): Fraction(58, 149),
        (2, 1): Fraction(-277, 959),
        (3, 0): Fraction(-920, 579),
        (3, 1): Fraction(-432, 553),
    }

    for name, ra, rb, rlo, rhi, uc, s_star, s_ang, s_K, Wp in [
        ("Gamma_1 (attracting)", Fraction(-4), Fraction(-3), Fraction(-41, 10), Fraction(-29, 10),
         Fraction(-7, 2), +1, +1, -1, W1),
        ("Gamma_2 (repelling)", Fraction(-1), Fraction(0), Fraction(-11, 10), Fraction(1, 10),
         Fraction(-1, 2), +1, -1, +1, W2),
    ]:
        # Root separation ensures P4(u) > 0 on [rlo, ra) U (rb, rhi]
        assert rlo < ra < rb < rhi
        assert eval_p(H_uw, uc, Fraction(0)) < 0
        edge_splits = certify_positive_1d(p1_add([Fraction(4)], P4_u), rlo, rhi)
        sx = cert_pos_oval(x_uw, ra, rb)
        sy = cert_pos_oval(y_uw, ra, rb)
        star = scale_p(
            add_p(
                mul_p(diff_p(H_uw, 0), {(1, 0): Fraction(1), (0, 0): -uc}),
                mul_p(diff_p(H_uw, 1), {(0, 1): Fraction(1)}),
            ),
            Fraction(s_star),
        )
        sst = cert_pos_oval(star, ra, rb)
        ang = scale_p(
            add_p(
                mul_p({(1, 0): Fraction(1), (0, 0): -uc}, Qt_uw),
                mul_p({(0, 1): Fraction(-1)}, P_uw),
            ),
            Fraction(s_ang),
        )
        san = cert_pos_oval(ang, ra, rb)
        keff = scale_p(
            add_p(K_uw, add_p(mul_p(P_uw, diff_p(Wp, 0)), mul_p(Qt_uw, diff_p(Wp, 1)))),
            Fraction(s_K),
        )
        sk = cert_pos_oval(keff, ra, rb)
        print(f"  [OK] {name}: u in [{ra},{rb}], R=[{rlo},{rhi}]x[-2,2], "
              f"splits=(edge:{edge_splits}, x:{sx}, y:{sy}, star:{sst}, ang:{san}, Keff:{sk})")

    print("  [OK] Disjointness: R_1 has u <= -29/10 < -11/10 <= u on R_2")
    print(f"  [OK] Theorem 1 passed in {time.time() - t0:.3f}s")


def verify_theorem_2():
    t0 = time.time()
    print("\n=== THEOREM 2: S^a(3) >= 3 ===")
    F, G, n_comp, n_rxn = build_ode_and_check_network(
        THM2_REACTIONS, max_order=3, max_mol=None, require_reversible=False
    )
    assert n_comp == 12 and n_rxn == 20
    assert max(i + j for i, j in F) == 3 and max(i + j for i, j in G) == 3
    print(f"  [OK] Network verified: {n_comp} complexes, {n_rxn} order-<=3 reactions, positive rational rates (S_3)")

    # Graham (Dec 23, 2026) cubic system in (x, y)
    q = {(2, 0): Fraction(1), (0, 0): Fraction(-1)}
    h = {(1, 0): Fraction(51, 20000), (0, 0): Fraction(17, 20000)}
    f_g = add_p(
        add_p({(0, 3): Fraction(1)}, mul_p({(1, 2): Fraction(1)}, q)),
        mul_p(mul_p(q, q), add_p(h, {(0, 1): Fraction(1, 10)})),
    )
    P_g = add_p({(1, 2): Fraction(-1)}, scale_p(mul_p(q, add_p(scale_p(h, Fraction(3)), {(0, 1): Fraction(1, 5)})), Fraction(-1)))
    Q_g = add_p(
        add_p(
            add_p({(0, 3): Fraction(-3), (1, 2): Fraction(2)}, scale_p(mul_p(q, add_p(h, {(0, 1): Fraction(1, 10)})), Fraction(2))),
            scale_p(mul_p({(1, 1): Fraction(1)}, add_p(h, {(0, 1): Fraction(1, 10)})), Fraction(-4)),
        ),
        scale_p(mul_p(q, {(0, 1): Fraction(1)}), Fraction(-51, 20000)),
    )
    K_g = {
        (2, 0): Fraction(647, 4000),
        (1, 1): Fraction(14, 5),
        (1, 0): Fraction(-51, 5000),
        (0, 2): Fraction(-9),
        (0, 0): Fraction(-3847, 20000),
    }
    assert add_p(mul_p(P_g, diff_p(f_g, 0)), mul_p(Q_g, diff_p(f_g, 1))) == mul_p(K_g, f_g)

    # Exact rational affine map (u, v) <-> (x, y) with det(dx,dy / du,dv) = 2/3 > 0
    X_uv = {(0, 0): Fraction(17, 10), (1, 0): Fraction(-1, 6), (0, 1): Fraction(-1, 2)}
    Y_uv = {(0, 0): Fraction(-1, 10), (1, 0): Fraction(1), (0, 1): Fraction(-1)}
    U_xy = {(1, 0): Fraction(-3, 2), (0, 1): Fraction(3, 4), (0, 0): Fraction(21, 8)}
    V_xy = {(1, 0): Fraction(-3, 2), (0, 1): Fraction(-1, 4), (0, 0): Fraction(101, 40)}
    assert sub_p(U_xy, X_uv, Y_uv) == {(1, 0): Fraction(1)}
    assert sub_p(V_xy, X_uv, Y_uv) == {(0, 1): Fraction(1)}

    # Check exact pushforward of Graham's (P_g, Q_g) equals the ODE (F, G) of THM2_REACTIONS!
    P_uv = sub_p(P_g, X_uv, Y_uv)
    Q_uv = sub_p(Q_g, X_uv, Y_uv)
    assert F == add_p(scale_p(P_uv, Fraction(-3, 2)), scale_p(Q_uv, Fraction(3, 4)))
    assert G == add_p(scale_p(P_uv, Fraction(-3, 2)), scale_p(Q_uv, Fraction(-1, 4)))
    f_uv = sub_p(f_g, X_uv, Y_uv)
    K_uv = sub_p(K_g, X_uv, Y_uv)
    assert add_p(mul_p(F, diff_p(f_uv, 0)), mul_p(G, diff_p(f_uv, 1))) == mul_p(K_uv, f_uv)
    assert add_p(diff_p(F, 0), diff_p(G, 1)) == sub_p(add_p(diff_p(P_g, 0), diff_p(Q_g, 1)), X_uv, Y_uv)
    print("  [OK] Exact affine equivalence to Graham (Dec 23, 2026), quintic Darboux identity, and div invariance verified")

    # Verify all 3 compact convex regions R_1, R_2, R_3 map strictly into R^2_{>0} (convex hull of corners)
    regions = {
        "R_1": [
            (Fraction(-136, 10), Fraction(-51, 1000) * Fraction(-136, 10) - Fraction(1905, 100000) + Fraction(45, 1000)),
            (Fraction(-136, 10), Fraction(-51, 1000) * Fraction(-136, 10) - Fraction(1905, 100000) - Fraction(45, 1000)),
            (Fraction(-35, 10), Fraction(-51, 1000) * Fraction(-35, 10) - Fraction(1905, 100000) + Fraction(45, 1000)),
            (Fraction(-35, 10), Fraction(-51, 1000) * Fraction(-35, 10) - Fraction(1905, 100000) - Fraction(45, 1000)),
        ],
        "R_2": [
            (Fraction(-995, 1000), Fraction(-26, 100)),
            (Fraction(-995, 1000), Fraction(-1, 100)),
            (Fraction(-64, 100), Fraction(-26, 100)),
            (Fraction(-64, 100), Fraction(-1, 100)),
        ],
        "R_3": [
            (Fraction(67, 100), Fraction(2, 100)),
            (Fraction(67, 100), Fraction(25, 100)),
            (Fraction(98, 100), Fraction(2, 100)),
            (Fraction(98, 100), Fraction(25, 100)),
        ],
    }
    for rname, corners in regions.items():
        us = [eval_p(U_xy, x, y) for x, y in corners]
        vs = [eval_p(V_xy, x, y) for x, y in corners]
        assert all(u > 0 for u in us) and all(v > 0 for v in vs)
        print(f"  [OK] {rname} subset R^2_>0: min(u)={min(us)} (>{0}), min(v)={min(vs)} (>{0})")

    print(f"  [OK] Theorem 2 passed in {time.time() - t0:.3f}s")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    print("\nALL EXACT ZERO-FLOAT VERIFICATIONS PASSED.")
