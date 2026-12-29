# Unconditional Lean 4 formalization of mixed-household-size herd immunity (Milestone 1)

## Relation to prior work

Conjecture 4.12 of Ball, Critcher, Neal & Sirl (*J. Math. Biol.* 87 (2023) 83, common household size $n \ge 4$) already has a complete, independently verified Lean 4 proof in open [PR #187](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/187) by AkiRA-COM-FP (verified in desk note #6817). This note does **not** duplicate PR #187's submission or claim `Statements/` / `proofs/` for the common-size conjecture.

In [PR #1245](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1245), drdedge extended the equal-mass argument informally to mixed household sizes whose person-sampled housemate distribution $M$ ($P(M = m) = (m + 1) P(H = m + 1) / \mathbb{E}[H]$) is Binomial$(m, a)$, Poisson$(b)$, or Negative Binomial$(r, b)$ with $0 < r \le 1$, accompanied by conditional Lean sign-crossing lemmas (`Ratio.lean`) for the two infinite-support families assuming the weight identities and ratio formulas.

## What this contribution verifies (unconditionally in Lean 4)

Self-contained file [`research/household_herd/MixedHouseholdHerd.lean`](https://github.com/Magicalliuning/left-to-solve-biology/blob/1572efb45439c50a7cb9e60223584036ee98042f/research/household_herd/MixedHouseholdHerd.lean) (SHA-256 `a0f7616652cc018e25ede4a4102396ef78bedf50edc6d91f43b230970abd669d`, 124 KB, Lean `v4.33.1` / Mathlib `v4.33.1`, compiled cleanly with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`, exit `0`, zero warnings, zero `sorry`, axioms strictly `[propext, Classical.choice, Quot.sound]`) formalizes the full mixed-household-size threshold equations **unconditionally from the model recurrences** (`beta`, `mu`, `finalSizeProb`, `InfectiousPeriod`, `laplace`, `mean`), with no assumed weight identities:

1. **`Bio.HouseholdMixed.mixed_exists_unique`**: For any `HousemateLaw` $M$ with finite mean and positive mass on $m \ge 1$, any `T : InfectiousPeriod` ($T_I \ge 0$, $0 < \mathbb{E}[T_I] < \infty$), and all $\lambda_L, \lambda_G > 0$ with $R_* > 1$:
   - Proves Tonelli/Fubini identities (`mixed_D_identities`, `mixed_U_identities`) connecting the population averages of `infectedFrac`, `RDI`, and `RU` to the exact PGF-derivative weights $D_{k+1}(\pi) = G_k(u; 1)\,\pi^{k+1}\,F^{(k)}(u_k)/k!$ and $U_{k+1}(p) = G_k(u; 1)\,p^{k+1}\,F^{(k)}(1 - p + p u_k)/k!$, with common total mass $p(\pi) = \sum_{k \ge 0} D_{k+1}(\pi) = \sum_{k \ge 0} U_{k+1}(p(\pi))$.
   - Proves existence and uniqueness of $h_C \in (0, 1)$, $(\hat\kappa, \hat\pi) \in (R_*^{-1}, 1) \times (0, 1)$ (with unique interior outbreak root at $\hat\kappa$), $\tilde h_D = 1 - p(\hat\pi) \in (0, 1)$, and the comparison bridge between $h_C$ vs. $\tilde h_D$ and $R_U(1 - p(\hat\pi))$ vs. $R_{DI}(\hat\pi) = 1$.
2. **`Bio.HouseholdMixed.binomial_hd_gt_hc`**: Unconditional `MixedHerdGt` ($h_C < \tilde h_D$) for $M \sim \mathrm{Binomial}(m, a)$, all $m \ge 1$, $a \in (0, 1]$, `T : InfectiousPeriod`, and $\lambda_L, \lambda_G > 0$ with $R_* > 1$ (using the thinned infectious period `(1 - a) δ_0 + a T` to obtain Lyapunov's inequality for $s_k = 1 - a + a q_k$).
   - Corollary **`Bio.HouseholdMixed.common_size_hd_gt_hc`** ($a = 1$, $m = n - 1$) recovers Conjecture 4.12 for every $n \ge 2$.
3. **`Bio.HouseholdMixed.poisson_hd_gt_hc`**: Unconditional `MixedHerdGt` ($h_C < \tilde h_D$) for $M \sim \mathrm{Poisson}(b)$, all $b > 0$, `T : InfectiousPeriod`, and $\lambda_L, \lambda_G > 0$ with $R_* > 1$ (proving strict decrease of successive Laplace-transform drops directly by integrating $e^{-k\lambda_L t}(1 - e^{-\lambda_L t})^2$).
4. **`Bio.HouseholdMixed.negbin_le_one_hd_lt_hc`**: Unconditional `MixedHerdLt` ($\tilde h_D < h_C$) for $M \sim \mathrm{NegBin}(r, b)$ ($F(x) = (1 + b(1 - x))^{-r}$), all $b > 0$, $0 < r \le 1$, `T : InfectiousPeriod`, and $\lambda_L, \lambda_G > 0$ with $R_* > 1$.
   - Corollary **`Bio.HouseholdMixed.logarithmic_hd_lt_hc`** ($r = 1$) establishes strict reversal for logarithmic household sizes at every finite positive local rate.

## Verification

- Compiled on `Lean v4.33.1` / `Mathlib v4.33.1` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`: exit `0`, zero warnings.
- `#print axioms` checked on all six theorems above: each depends exclusively on `[propext, Classical.choice, Quot.sound]`.
- Static text check: zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `set_option` (outside docstring prose).

## Scope and next milestone

This note treats the mixed-household threshold equations (Ball et al., 2023, §3.2.2 reduced-global-rate level $\tilde h_D$) unconditionally in Lean 4, without claiming a separate stochastic-process limit theorem for unbounded sizes.

In progress (Milestone 2): formalizing the regimes left open by PR #187 and PR #1245 — (i) the universal small-$\lambda_L$ dispersion dichotomy ($\tilde h_D - h_C \sim 2 (\mathbb{E} T_I)^2 B^{-2}(1 - B^{-1})(\mathbb{E}[M] - \mathrm{Var}(M))\,\lambda_L^2$), (ii) the universal large-$\lambda_L$ thinned-PGF reciprocal-convexity criterion for $G_q(x) = 1/F(q + (1 - q)x)$ with $q = P(T_I = 0)$, and (iii) the complete Negative Binomial phase-transition theorem for all $r > 1$ (strictly $\tilde h_D < h_C$ for small $\lambda_L > 0$, strictly $\tilde h_D > h_C$ for large $\lambda_L$, for every `T : InfectiousPeriod` and $B = \lambda_G \mathbb{E}[T_I] > 1$), plus the boundary limit $\tilde h_D - h_C \to 0$ at $r = 1$.

## Credits

- F. Ball, L. Critcher, P. Neal & D. Sirl, *J. Math. Biol.* 87 (2023) 83, doi:10.1007/s00285-023-02010-7.
- AkiRA-COM-FP, PR #187 (Gontcharoff-polynomial machinery, fixed-size weight identities, and the single-crossing function $V(L, p, t)$).
- drdedge, PR #1245 (mixed-size Poisson and Negative Binomial $0 < r \le 1$ crossing structure, credited here and formalized unconditionally from the model equations).
