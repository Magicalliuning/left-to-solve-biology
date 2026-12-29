# Verification of $R^a(3) \ge 2$ ($W^a(3) \ge 2, M^a(3) \ge 2$) and $S^a(3) \ge 3$

Self-contained, zero-float, pure Python 3.12 standard-library (`fractions.Fraction` only) verifier for the results in `notes/planar-mass-action-hilbert-number/Magicalliuning-1.md`.

Run:

```bash
python3 -IB verification/planar-mass-action-hilbert-number/verify_wa3_sa3.py
```

The script verifies in `< 0.05 s`:

1. **Theorem 1 ($R^a(3) \ge 2$, hence $W^a(3) \ge 2$, $M^a(3) \ge 2$):**
   - Checks the hardcoded 36-reaction (18 strictly reversible pairs) trimolecular network on all 10 complexes $\{(i,j) \in \mathbb{Z}_{\ge 0}^2 : i+j \le 3\}$: positive integer rates, strict reversibility, single strongly connected component (BFS).
   - Verifies the exact polynomial Darboux identity $F H_x + G H_y = K_{xy} H_{xy}$ in $\mathbb{Z}[x, y]$ for the irreducible quartic $H(u, v) = (v - u^2)^2 + u(u+1)(u+3)(u+4)$ under the integer affine chart $u = x - 3y + 15$, $v = 3x + 2y - 22$ ($\det = 11$).
   - Certifies both ovals $\Gamma_1$ ($u \in [-4,-3]$, attracting) and $\Gamma_2$ ($u \in [-1,0]$, repelling) via exact 0-split rational Bernstein positivity in $(u, w) = (u, v - u^2)$ coordinates: positive-quadrant inclusion ($x > 0, y > 0$), trapping rectangles, star-shapedness, strictly nonzero angular velocity, and hyperbolicity/isolation via explicit rational functions $W_1, W_2$ (Graham's Lemma 5).
2. **Theorem 2 ($S^a(3) \ge 3$):**
   - Checks the hardcoded 20-reaction order-$\le 3$ mass-action network ($\mathbb{S}_3$) with positive rational rates.
   - Verifies exact affine pushforward equality to Peter Graham's cubic system (December 23, 2026) under $x = \tfrac{17}{10} - \tfrac{1}{6}u - \tfrac{1}{2}v$, $y = -\tfrac{1}{10} + u - v$ ($\det = 2/3 > 0$), exact quintic Darboux identity, divergence invariance, and exact rational inclusion of all three regions $R_1, R_2, R_3$ inside $\mathbb{R}^2_{>0}$.
