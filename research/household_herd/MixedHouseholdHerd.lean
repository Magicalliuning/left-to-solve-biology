import Mathlib

/-!
# Mixed-Household-Size Herd Immunity: Unconditional Formalization (Milestones 1 & 2)

Unconditional Lean 4 (`v4.33.1` / Mathlib `v4.33.1`) formalization of the household
SIR threshold equations of Ball, Critcher, Neal & Sirl (*J. Math. Biol.* 87 (2023) 83)
for arbitrary person-sampled housemate distributions `M` with finite positive mean.

Credits and relation to prior work:
- The Gontcharoff-polynomial machinery, fixed-size weight identities, and binomial
  single-crossing function `V(L, p, t)` build on AkiRA-COM-FP's Lean proof of
  Conjecture 4.12 (PR #187).
- The mixed-size extension for Binomial, Poisson, and Negative Binomial (`0 < r ≤ 1`)
  housemate laws was formulated informally by drdedge in PR #1245 (with conditional
  Lean crossing lemmas only for the two infinite-support cases). Here all three
  families — plus the general large-`λ_L` limit criterion, the general small-`λ_L`
  dispersion dichotomy, and the complete Negative Binomial `r > 1` phase transition —
  are proved **unconditionally** from the model recurrences `beta`, `mu`,
  `finalSizeProb`, and `InfectiousPeriod`, with no assumed weight identities.

Main theorems (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
- `mixed_exists_unique`: existence, uniqueness, and equal-mass threshold
  comparison bridge for any `HousemateLaw` with finite mean and positive mass on `m ≥ 1`.
- `binomial_hd_gt_hc`: `hC < h̃_D` for `M ~ Binomial(m, a)`, `m ≥ 1`, `0 < a ≤ 1`.
- `common_size_hd_gt_hc`: Conjecture 4.12 for all `n ≥ 2` (corollary at `a = 1`).
- `poisson_hd_gt_hc`: `hC < h̃_D` for `M ~ Poisson(b)`, `b > 0`.
- `negbin_le_one_hd_lt_hc`: `h̃_D < hC` for `M ~ NegBin(r, b)`, `b > 0`, `0 < r ≤ 1`.
- `logarithmic_hd_lt_hc`: strict reversal for logarithmic household sizes (`r = 1`).
- `large_lamL_limit_criterion`: universal `λ_L → ∞` sign/equality criterion for arbitrary
  `M` and `T` via `infRU M (zeroMass T) (λ_G * E[T_I]) (1 - infSurv M (zeroMass T) π_∞)` vs `1`.
- `large_lamL_negbin_gt`: `hC < h̃_D` for sufficiently large `λ_L`, for all `r > 1`, `b > 0`,
  any `T` (including `P(T_I = 0) > 0`), and any `λ_G > 0` with `λ_G * E[T_I] * (1 + (1 - q₀) r b) > 1`.
- `negbin_one_limit_eq`: for `r = 1`, `h̃_D < hC` for all `λ_L > 0` and `|h̃_D - hC| → 0` as `λ_L → ∞`.
- `small_lamL_dispersion_dichotomy`: for any `M` with finite third moment, any `T`, and
  `λ_G * E[T_I] > 1`, `Var(M) > E[M]` gives `h̃_D < hC` and `Var(M) < E[M]` gives `hC < h̃_D`
  for all sufficiently small `λ_L > 0`.
- `negbin_gt_one_phase_transition`: for every `r > 1`, `b > 0`, `T`, and `λ_G * E[T_I] > 1`,
  `h̃_D < hC` for sufficiently small `λ_L > 0` and `hC < h̃_D` for sufficiently large `λ_L`.
-/

namespace Bio.HouseholdMixed

open scoped BigOperators Topology
open Finset Filter MeasureTheory

/-! ### Section 1: Model primitives and Gontcharoff polynomials -/

/-- The solution `β_k` of `∑_{i=1}^{k} C(k,i) β_i φ(i λL)^(k-i) = k` for `k ≥ 1`. -/
noncomputable def beta (φ : ℝ → ℝ) (lamL : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      ((k + 1 : ℕ) : ℝ) - ∑ i ∈ (Finset.Ico 1 (k + 1)).attach,
        (Nat.choose (k + 1) i.1 : ℝ) * beta φ lamL i.1 *
          φ ((i.1 : ℝ) * lamL) ^ (k + 1 - i.1)
  termination_by k => k
  decreasing_by exact (Finset.mem_Ico.mp i.2).2

/-- Mean size `μ_m` of a local epidemic started by one index infection in a household
of total size `m` (1 index infective plus `m - 1` susceptibles). -/
noncomputable def mu (φ : ℝ → ℝ) (lamL : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (m : ℝ) - ∑ k ∈ Finset.Ico 1 m,
    (Nat.choose (m - 1) k : ℝ) * beta φ lamL k * φ ((k : ℝ) * lamL) ^ (m - k)

/-- Probability that exactly `v` members of a household of size `n` are infected,
when each member independently avoids infection from outside with probability `π`. -/
noncomputable def finalSizeProb (φ : ℝ → ℝ) (lamL π : ℝ) (n : ℕ) : ℕ → ℝ
  | v =>
      (Nat.choose n v : ℝ) * π ^ (n - v) * φ (((n - v : ℕ) : ℝ) * lamL) ^ v -
        ∑ j ∈ (Finset.range v).attach,
          (Nat.choose (n - j.1) (v - j.1) : ℝ) * finalSizeProb φ lamL π n j.1 *
            φ (((n - v : ℕ) : ℝ) * lamL) ^ (v - j.1)
  termination_by v => v
  decreasing_by exact Finset.mem_range.mp j.2

/-- Single-household threshold parameter `R_* = μ_n λG E[T_I]`. -/
noncomputable def Rstar (n : ℕ) (φ : ℝ → ℝ) (mT lamL lamG : ℝ) : ℝ :=
  mu φ lamL n * lamG * mT

/-- Single-household post-vaccination threshold parameter at uniform coverage `c`. -/
noncomputable def RU (n : ℕ) (φ : ℝ → ℝ) (mT lamL lamG c : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (n + 1),
    (Nat.choose n v : ℝ) * c ^ v * (1 - c) ^ (n - v) *
      (((n - v : ℕ) : ℝ) / (n : ℝ)) * mu φ lamL (n - v) * lamG * mT

/-- Single-household expected fraction infected by the first epidemic. -/
noncomputable def infectedFrac (n : ℕ) (φ : ℝ → ℝ) (lamL π : ℝ) : ℝ :=
  (∑ v ∈ Finset.range (n + 1), (v : ℝ) * finalSizeProb φ lamL π n v) / (n : ℝ)

/-- Single-household threshold parameter for a second epidemic after the first one. -/
noncomputable def RDI (n : ℕ) (φ : ℝ → ℝ) (mT lamL lamG π : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (n + 1),
    finalSizeProb φ lamL π n v * (((n - v : ℕ) : ℝ) / (n : ℝ)) *
      mu φ lamL (n - v) * lamG * mT

/-- Nonnegative infectious period with positive finite mean. -/
structure InfectiousPeriod where
  law : Measure ℝ
  isProb : IsProbabilityMeasure law
  nonneg : ∀ᵐ t ∂law, (0 : ℝ) ≤ t
  integrable_id : Integrable (fun t : ℝ => t) law
  mean_pos : 0 < ∫ t, t ∂law

/-- Laplace transform `φ(θ) = E[exp(-θ T_I)]`. -/
noncomputable def laplace (T : InfectiousPeriod) (θ : ℝ) : ℝ :=
  ∫ t, Real.exp (-(θ * t)) ∂T.law

/-- Mean infectious period `E[T_I]`. -/
noncomputable def mean (T : InfectiousPeriod) : ℝ :=
  ∫ t, t ∂T.law

/-- Gontcharoff-type polynomial `G u i x` satisfying
`x ^ i = ∑ j ≤ i, C(i, j) * u j ^ (i - j) * G u j x`. -/
noncomputable def G (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | i => fun x => x ^ i - ∑ j ∈ (range i).attach, (i.choose j.1 : ℝ) * u j.1 ^ (i - j.1) * G u j.1 x
  termination_by i => i
  decreasing_by exact mem_range.mp j.2

lemma G_eq (u : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    G u i x = x ^ i - ∑ j ∈ range i, (i.choose j : ℝ) * u j ^ (i - j) * G u j x := by
  rw [G]
  beta_reduce
  congr 1
  exact sum_attach (range i) (fun j => (i.choose j : ℝ) * u j ^ (i - j) * G u j x)

lemma G_zero (u : ℕ → ℝ) (x : ℝ) : G u 0 x = 1 := by
  rw [G_eq]; simp

lemma G_sum (u : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    ∑ j ∈ range (i + 1), (i.choose j : ℝ) * u j ^ (i - j) * G u j x = x ^ i := by
  rw [sum_range_succ, G_eq u i x]; simp

def sh (u : ℕ → ℝ) : ℕ → ℝ := fun j => u (j + 1)

lemma choose_shift (i j : ℕ) :
    ((i + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((i : ℝ) + 1) * (i.choose j : ℝ) := by
  have h := Nat.add_one_mul_choose_eq i j
  have h' : ((i : ℝ) + 1) * (i.choose j : ℝ) = ((i + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast h
  exact h'.symm

lemma G_hasDeriv (i : ℕ) : ∀ (u : ℕ → ℝ) (x : ℝ),
    HasDerivAt (G u (i + 1)) (((i : ℝ) + 1) * G (sh u) i x) x := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u x
    have hfun : G u (i + 1) = fun y => y ^ (i + 1) -
        (∑ j ∈ range i, ((i + 1).choose (j + 1) : ℝ) * u (j + 1) ^ (i + 1 - (j + 1)) * G u (j + 1) y
          + u 0 ^ (i + 1)) := by
      funext y
      rw [G_eq, sum_range_succ']
      simp [G_zero]
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => y ^ (i + 1)) (((i : ℝ) + 1) * x ^ i) x := by
      simpa using hasDerivAt_pow (i + 1) x
    have h2 : HasDerivAt (fun y : ℝ => ∑ j ∈ range i, ((i + 1).choose (j + 1) : ℝ) *
        u (j + 1) ^ (i + 1 - (j + 1)) * G u (j + 1) y + u 0 ^ (i + 1))
        (∑ j ∈ range i, ((i + 1).choose (j + 1) : ℝ) * u (j + 1) ^ (i + 1 - (j + 1)) *
          (((j : ℝ) + 1) * G (sh u) j x)) x := by
      refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun j hj => ?_)
      exact (ih j (mem_range.mp hj) u x).const_mul _
    refine (h1.sub h2).congr_deriv ?_
    rw [G_eq (sh u) i x, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have := choose_shift i j
    simp only [sh, Nat.add_sub_add_right]
    linear_combination (u (j + 1) ^ (i - j) * G (sh u) j x) * this

lemma G_at_start (u : ℕ → ℝ) (i : ℕ) : G u (i + 1) (u 0) = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [G_eq, sum_range_succ', sum_eq_zero]
    · simp [G_zero]
    · intro j hj
      rw [ih j (mem_range.mp hj), mul_zero]

lemma G_continuous (u : ℕ → ℝ) (i : ℕ) : Continuous (G u i) := by
  cases i with
  | zero => exact continuous_const.congr fun x => (G_zero u x).symm
  | succ i => exact continuous_iff_continuousAt.mpr fun x => (G_hasDeriv i u x).continuousAt

lemma sh_antitone {u : ℕ → ℝ} (hu : Antitone u) : Antitone (sh u) :=
  fun _ _ h => hu (Nat.succ_le_succ h)

lemma G_pos (i : ℕ) : ∀ (u : ℕ → ℝ), Antitone u → ∀ x, u 0 < x → 0 < G u i x := by
  induction i with
  | zero => intro u _ x _; rw [G_zero]; exact one_pos
  | succ i ih =>
    intro u hu x hx
    have hmono : StrictMonoOn (G u (i + 1)) (Set.Ici (u 0)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) (G_continuous u _).continuousOn ?_
      intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(G_hasDeriv i u y).deriv]
      have := ih (sh u) (sh_antitone hu) y (lt_of_le_of_lt (hu (Nat.zero_le 1)) hy)
      positivity
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
    rwa [G_at_start] at this

lemma G_nonneg (i : ℕ) (u : ℕ → ℝ) (hu : Antitone u) (x : ℝ) (hx : u 0 ≤ x) : 0 ≤ G u i x := by
  rcases hx.lt_or_eq with h | h
  · exact (G_pos i u hu x h).le
  · cases i with
    | zero => rw [G_zero]; exact zero_le_one
    | succ i => rw [← h, G_at_start]

lemma G_affine (p : ℝ) (i : ℕ) : ∀ (u : ℕ → ℝ) (x : ℝ),
    G (fun j => 1 - p + p * u j) i (1 - p + p * x) = p ^ i * G u i x := by
  induction i with
  | zero => intro u x; simp [G_zero]
  | succ i ih =>
    intro u x
    let h : ℝ → ℝ := fun y => G (fun j => 1 - p + p * u j) (i + 1) (1 - p + p * y) -
      p ^ (i + 1) * G u (i + 1) y
    have hd : ∀ y, HasDerivAt h 0 y := by
      intro y
      have hin : HasDerivAt (fun y : ℝ => 1 - p + p * y) p y := by
        simpa using ((hasDerivAt_id y).const_mul p).const_add (1 - p)
      have h1 := (G_hasDeriv i (fun j => 1 - p + p * u j) (1 - p + p * y)).comp y hin
      have h2 := (G_hasDeriv i u y).const_mul (p ^ (i + 1))
      have h3 := h1.sub h2
      have hih := ih (sh u) y
      have e : sh (fun j => 1 - p + p * u j) = fun j => 1 - p + p * sh u j := rfl
      rw [e, hih] at h3
      exact h3.congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x (u 0)
    have h0 : h (u 0) = 0 := by
      have h1 := G_at_start (fun j => 1 - p + p * u j) i
      simp only [h, h1, G_at_start, mul_zero, sub_zero]
    have : h x = 0 := hc.trans h0
    simp only [h] at this
    linarith

/-- Closed form for a constant sequence `u ≡ q`: `G (fun _ => q) i x = (x - q)^i`. -/
lemma G_const (q : ℝ) (i : ℕ) (x : ℝ) : G (fun _ => q) i x = (x - q) ^ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [G_eq]
    have : ∑ j ∈ range i, (i.choose j : ℝ) * q ^ (i - j) * G (fun _ => q) j x + (x - q) ^ i =
        x ^ i := by
      have hsum : ∑ j ∈ range (i + 1), (x - q) ^ j * q ^ (i - j) * (i.choose j : ℝ) = x ^ i := by
        simpa [sub_add_cancel] using (add_pow (x - q) q i).symm
      rw [sum_range_succ] at hsum
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hsum
      rw [← hsum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [ih j (mem_range.mp hj)]
      ring
    linarith

noncomputable def S (u : ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (M + 1), ((M : ℝ) - i) * ((M.choose i : ℝ) * u i ^ (M - i) * G u i x)

lemma S_hasDeriv (u : ℕ → ℝ) (M : ℕ) (x : ℝ) :
    HasDerivAt (S u (M + 1)) (((M : ℝ) + 1) * S (sh u) M x) x := by
  have hfun : S u (M + 1) = fun y =>
      ∑ i ∈ range (M + 1), (((M + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) *
        (((M + 1).choose (i + 1) : ℝ) * u (i + 1) ^ (M + 1 - (i + 1)) * G u (i + 1) y)
        + ((M : ℝ) + 1) * u 0 ^ (M + 1) := by
    funext y
    rw [S, sum_range_succ']
    simp [G_zero]
  rw [hfun]
  have h2 := HasDerivAt.fun_sum (u := range (M + 1)) (x := x) fun i _ =>
    ((G_hasDeriv i u x).const_mul (((M + 1).choose (i + 1) : ℝ) * u (i + 1) ^ (M + 1 - (i + 1)))).const_mul
      (((M + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ))
  refine (h2.add_const _).congr_deriv ?_
  rw [S, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := choose_shift M i
  simp only [sh, Nat.add_sub_add_right]
  push_cast
  linear_combination (((M : ℝ) - i) * u (i + 1) ^ (M - i) * G (sh u) i x) * this

lemma S_at_start (u : ℕ → ℝ) (M : ℕ) : S u M (u 0) = M * u 0 ^ M := by
  rw [S, sum_range_succ', sum_eq_zero]
  · simp [G_zero]
  · intro i _
    rw [G_at_start]; ring

lemma S_le (u : ℕ → ℝ) (hu : Antitone u) (h0 : ∀ i, 0 ≤ u i) (M : ℕ) (x : ℝ) (hx : u 0 ≤ x) :
    S u M x ≤ M * x ^ M := by
  rw [← G_sum u M x, mul_sum, S]
  refine sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ (M.choose i : ℝ) * u i ^ (M - i) * G u i x :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 i) _)) (G_nonneg i u hu x hx)
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  nlinarith

lemma S_mono (M : ℕ) : ∀ (u v : ℕ → ℝ), Antitone u → Antitone v → (∀ i, 0 ≤ u i) →
    (∀ i, u i ≤ v i) → ∀ x, v 0 ≤ x → S u M x ≤ S v M x := by
  induction M with
  | zero => intro u v _ _ _ _ x _; simp [S]
  | succ M ih =>
    intro u v hu hv h0 huv x hx
    have hd : ∀ y, HasDerivAt (fun y => S v (M + 1) y - S u (M + 1) y)
        (((M : ℝ) + 1) * S (sh v) M y - ((M : ℝ) + 1) * S (sh u) M y) y :=
      fun y => (S_hasDeriv v M y).sub (S_hasDeriv u M y)
    have hmono : MonotoneOn (fun y => S v (M + 1) y - S u (M + 1) y) (Set.Ici (v 0)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(hd y).deriv, ← mul_sub]
      have := ih (sh u) (sh v) (sh_antitone hu) (sh_antitone hv) (fun i => h0 _) (fun i => huv _) y
        (le_trans (hv (Nat.zero_le 1)) hy.le)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
    have h1 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    have h2 := S_le u hu h0 (M + 1) (v 0) (huv 0)
    have h3 := S_at_start v (M + 1)
    simp only at h1
    linarith

/-! ### Section 2: Fixed-size weight identities -/

def U (φ : ℝ → ℝ) (lamL : ℝ) : ℕ → ℝ := fun j => φ (((j + 1 : ℕ) : ℝ) * lamL)

noncomputable def w (u : ℕ → ℝ) (M j : ℕ) : ℝ := (M.choose j : ℝ) * u j ^ (M - j) * G u j 1

lemma w_sum (u : ℕ → ℝ) (M : ℕ) : ∑ j ∈ range (M + 1), w u M j = 1 := by
  have := G_sum u M 1
  simpa [w] using this

lemma beta_succ (φ : ℝ → ℝ) (lamL : ℝ) (k : ℕ) :
    beta φ lamL (k + 1) = ((k : ℝ) + 1) * G (U φ lamL) k 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [beta, sum_attach (Ico 1 (k + 1)) (fun i => (Nat.choose (k + 1) i : ℝ) * beta φ lamL i *
      φ ((i : ℝ) * lamL) ^ (k + 1 - i)), sum_Ico_eq_sum_range, G_eq, one_pow, mul_sub, mul_one, mul_sum,
      Nat.cast_add_one]
    congr 1
    refine sum_congr (by simp) fun j hj => ?_
    have hj' : j < k := by simpa using hj
    rw [add_comm 1 j, ih j hj']
    have := choose_shift k j
    have e : φ (((j + 1 : ℕ) : ℝ) * lamL) = U φ lamL j := rfl
    rw [e, Nat.add_sub_add_right]
    linear_combination (G (U φ lamL) j 1 * U φ lamL j ^ (k - j)) * this

lemma sum_succ_w (u : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ range (M + 1), ((j : ℝ) + 1) * w u M j = (M : ℝ) + 1 - S u M 1 := by
  have h := w_sum u M
  have h2 : (M : ℝ) + 1 = ∑ j ∈ range (M + 1), ((M : ℝ) + 1) * w u M j := by
    rw [← mul_sum, h, mul_one]
  rw [h2, S, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [w]; ring

lemma mu_succ (φ : ℝ → ℝ) (lamL : ℝ) (M : ℕ) :
    mu φ lamL (M + 1) = (M : ℝ) + 1 - S (U φ lamL) M 1 := by
  rw [mu, if_neg (Nat.succ_ne_zero M), sum_Ico_eq_sum_range, S, sum_range_succ, Nat.cast_add_one]
  congr 1
  rw [sub_self, zero_mul, add_zero]
  refine sum_congr (by simp) fun j hj => ?_
  have hj' : j < M := by simpa using hj
  rw [add_comm 1 j, beta_succ]
  have h1 : ((M.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (M.choose j : ℝ) * ((M : ℝ) - j) := by
    have := Nat.choose_succ_right_eq M j
    have h' : ((M.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (M.choose j : ℝ) * ((M - j : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [h', Nat.cast_sub hj'.le]
  have e : φ (((j + 1 : ℕ) : ℝ) * lamL) = U φ lamL j := rfl
  rw [e, Nat.add_sub_cancel, Nat.add_sub_add_right]
  linear_combination (G (U φ lamL) j 1 * U φ lamL j ^ (M - j)) * h1

lemma expand_aux (u : ℕ → ℝ) (f : ℕ → ℝ) (n M : ℕ) (hM : M + 1 ≤ n) :
    ∑ j ∈ range n, f j * (((j : ℝ) + 1) * G u j 1 * (((M + 1).choose (j + 1) : ℝ) *
      u j ^ (M + 1 - (j + 1)))) = ((M : ℝ) + 1) * ∑ j ∈ range (M + 1), f j * w u M j := by
  have hsub : range (M + 1) ⊆ range n := range_subset_range.mpr hM
  rw [← sum_subset hsub, mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    have := choose_shift M j
    rw [w, Nat.add_sub_add_right]
    linear_combination (f j * G u j 1 * u j ^ (M - j)) * this
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma expand_id (u : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    (m : ℝ) = ∑ j ∈ range n, ((j : ℝ) + 1) * G u j 1 * ((m.choose (j + 1) : ℝ) *
      u j ^ (m - (j + 1))) := by
  cases m with
  | zero => simp
  | succ M =>
    have h := expand_aux u (fun _ => 1) n M hm
    simp only [one_mul] at h
    rw [h, w_sum, mul_one]; push_cast; ring

lemma expand_mu (φ : ℝ → ℝ) (lamL : ℝ) (n m : ℕ) (hm : m ≤ n) :
    (m : ℝ) * mu φ lamL m = ∑ j ∈ range n, ((j : ℝ) + 1) * (((j : ℝ) + 1) * G (U φ lamL) j 1 *
      ((m.choose (j + 1) : ℝ) * U φ lamL j ^ (m - (j + 1)))) := by
  cases m with
  | zero => simp
  | succ M =>
    rw [expand_aux (U φ lamL) (fun j => (j : ℝ) + 1) n M hm, sum_succ_w, mu_succ]
    push_cast; ring

lemma transfer (φ : ℝ → ℝ) (lamL : ℝ) (N : ℕ) (A T : ℕ → ℝ)
    (hA : ∀ j < N + 1, ∑ v ∈ range (N + 1 + 1), A v * (((N + 1 - v).choose (j + 1) : ℝ) *
      U φ lamL j ^ (N + 1 - v - (j + 1))) = ((N + 1).choose (j + 1) : ℝ) * T j) :
    (∑ v ∈ range (N + 1 + 1), A v * ((N + 1 - v : ℕ) : ℝ) =
      ((N : ℝ) + 1) * ∑ j ∈ range (N + 1), (N.choose j : ℝ) * G (U φ lamL) j 1 * T j) ∧
    (∑ v ∈ range (N + 1 + 1), A v * (((N + 1 - v : ℕ) : ℝ) * mu φ lamL (N + 1 - v)) =
      ((N : ℝ) + 1) * ∑ j ∈ range (N + 1), ((j : ℝ) + 1) *
        ((N.choose j : ℝ) * G (U φ lamL) j 1 * T j)) := by
  constructor
  · calc _ = ∑ v ∈ range (N + 1 + 1), ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * G (U φ lamL) j 1 *
          (A v * (((N + 1 - v).choose (j + 1) : ℝ) * U φ lamL j ^ (N + 1 - v - (j + 1)))) := by
          refine sum_congr rfl fun v _ => ?_
          rw [expand_id (U φ lamL) (N + 1) (N + 1 - v) (Nat.sub_le _ _), mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [← mul_sum, hA j (mem_range.mp hj)]
          have := choose_shift N j
          linear_combination (G (U φ lamL) j 1 * T j) * this
  · calc _ = ∑ v ∈ range (N + 1 + 1), ∑ j ∈ range (N + 1), ((j : ℝ) + 1) *
          (((j : ℝ) + 1) * G (U φ lamL) j 1) *
          (A v * (((N + 1 - v).choose (j + 1) : ℝ) * U φ lamL j ^ (N + 1 - v - (j + 1)))) := by
          refine sum_congr rfl fun v _ => ?_
          rw [expand_mu φ lamL (N + 1) (N + 1 - v) (Nat.sub_le _ _), mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [← mul_sum, hA j (mem_range.mp hj)]
          have := choose_shift N j
          linear_combination (((j : ℝ) + 1) * G (U φ lamL) j 1 * T j) * this

lemma wald (φ : ℝ → ℝ) (lamL π : ℝ) (n k : ℕ) (hk : k ≤ n) :
    ∑ v ∈ range (n + 1), finalSizeProb φ lamL π n v *
      (((n - v).choose k : ℝ) * φ ((k : ℝ) * lamL) ^ (n - v - k)) =
      (n.choose k : ℝ) * π ^ k * φ ((k : ℝ) * lamL) ^ (n - k) := by
  have hsub : range (n - k + 1) ⊆ range (n + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub, sum_range_succ]
  · have h := finalSizeProb.eq_1 φ lamL π n (n - k)
    rw [sum_attach (range (n - k)) (fun j => (Nat.choose (n - j) (n - k - j) : ℝ) *
      finalSizeProb φ lamL π n j * φ (((n - (n - k) : ℕ) : ℝ) * lamL) ^ (n - k - j)),
      Nat.sub_sub_self hk, Nat.choose_symm hk] at h
    rw [h, Nat.sub_sub_self hk, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one]
    have : ∑ v ∈ range (n - k), finalSizeProb φ lamL π n v *
        (((n - v).choose k : ℝ) * φ ((k : ℝ) * lamL) ^ (n - v - k)) =
        ∑ j ∈ range (n - k), (Nat.choose (n - j) (n - k - j) : ℝ) *
          finalSizeProb φ lamL π n j * φ ((k : ℝ) * lamL) ^ (n - k - j) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have e1 : (n - j).choose k = (n - j).choose (n - k - j) := by
        rw [← Nat.choose_symm (show k ≤ n - j by omega)]
        congr 1; omega
      have e2 : n - j - k = n - k - j := by omega
      rw [e1, e2]; ring
    rw [this]; ring
  · intro v hv0 hv
    rw [mem_range, not_lt] at hv
    rw [mem_range] at hv0
    rw [Nat.choose_eq_zero_of_lt (show n - v < k by omega)]
    simp

lemma binomial_transform (n k : ℕ) (hk : k ≤ n) (c q : ℝ) :
    ∑ v ∈ range (n + 1), (n.choose v : ℝ) * c ^ v * (1 - c) ^ (n - v) *
      (((n - v).choose k : ℝ) * q ^ (n - v - k)) =
      (n.choose k : ℝ) * ((1 - c) ^ k * (c + (1 - c) * q) ^ (n - k)) := by
  have hsub : range (n - k + 1) ⊆ range (n + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub, add_pow, mul_sum, mul_sum]
  · refine sum_congr rfl fun v hv => ?_
    have hv' := mem_range.mp hv
    have e : (n.choose v : ℝ) * ((n - v).choose k : ℝ) = (n.choose k : ℝ) * ((n - k).choose v : ℝ) := by
      have h1 := Nat.choose_mul (n := n) (k := k + v) (s := k) (by omega)
      have h2 := Nat.choose_mul (n := n) (k := k + v) (s := v) (by omega)
      have h3 : (k + v).choose k = (k + v).choose v := by
        rw [← Nat.choose_symm (show k ≤ k + v by omega)]; congr 1; omega
      rw [h3] at h1
      have e1 : k + v - k = v := by omega
      have e2 : k + v - v = k := by omega
      rw [e1] at h1
      rw [e2] at h2
      exact_mod_cast h2.symm.trans h1
    have e1 : n - v = k + (n - k - v) := by omega
    have e2 : n - v - k = n - k - v := by omega
    rw [e2, mul_pow]
    calc _ = ((n.choose v : ℝ) * ((n - v).choose k : ℝ)) * (c ^ v * (1 - c) ^ (n - v) * q ^ (n - k - v)) := by ring
      _ = _ := by rw [e, e1, pow_add]; ring
  · intro v hv0 hv
    rw [mem_range, not_lt] at hv
    rw [mem_range] at hv0
    rw [Nat.choose_eq_zero_of_lt (show n - v < k by omega)]
    simp

lemma finalSize_sum (φ : ℝ → ℝ) (lamL π : ℝ) (n : ℕ) (h0 : φ 0 = 1) :
    ∑ v ∈ range (n + 1), finalSizeProb φ lamL π n v = 1 := by
  have h := wald φ lamL π n 0 (Nat.zero_le n)
  simpa [h0] using h

lemma infectedFrac_eq (φ : ℝ → ℝ) (lamL π : ℝ) (N : ℕ) (h0 : φ 0 = 1) :
    infectedFrac (N + 1) φ lamL π =
      1 - ∑ j ∈ range (N + 1), w (U φ lamL) N j * π ^ (j + 1) := by
  have h := (transfer φ lamL N (finalSizeProb φ lamL π (N + 1))
    (fun j => π ^ (j + 1) * U φ lamL j ^ (N - j)) (fun j hj => by
      have := wald φ lamL π (N + 1) (j + 1) (by omega)
      rw [Nat.add_sub_add_right] at this
      rw [← mul_assoc]; exact this)).1
  have hs := finalSize_sum φ lamL π (N + 1) h0
  have h1 : ∑ v ∈ range (N + 1 + 1), (v : ℝ) * finalSizeProb φ lamL π (N + 1) v =
      ((N : ℝ) + 1) * ∑ v ∈ range (N + 1 + 1), finalSizeProb φ lamL π (N + 1) v -
        ∑ v ∈ range (N + 1 + 1), finalSizeProb φ lamL π (N + 1) v * ((N + 1 - v : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≤ N + 1 := by have := mem_range.mp hv; omega
    rw [Nat.cast_sub hv']; push_cast; ring
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [infectedFrac, h1, hs, h]
  push_cast
  rw [div_eq_iff hN]
  have : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * G (U φ lamL) j 1 *
      (π ^ (j + 1) * U φ lamL j ^ (N - j)) =
      ∑ j ∈ range (N + 1), w (U φ lamL) N j * π ^ (j + 1) :=
    sum_congr rfl fun j _ => by rw [w]; ring
  rw [this]; ring

lemma RDI_eq (φ : ℝ → ℝ) (mT lamL lamG π : ℝ) (N : ℕ) :
    RDI (N + 1) φ mT lamL lamG π =
      lamG * mT * ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * (w (U φ lamL) N j * π ^ (j + 1)) := by
  have h := (transfer φ lamL N (finalSizeProb φ lamL π (N + 1))
    (fun j => π ^ (j + 1) * U φ lamL j ^ (N - j)) (fun j hj => by
      have := wald φ lamL π (N + 1) (j + 1) (by omega)
      rw [Nat.add_sub_add_right] at this
      rw [← mul_assoc]; exact this)).2
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have h1 : RDI (N + 1) φ mT lamL lamG π = lamG * mT / ((N : ℝ) + 1) *
      ∑ v ∈ range (N + 1 + 1), finalSizeProb φ lamL π (N + 1) v *
        (((N + 1 - v : ℕ) : ℝ) * mu φ lamL (N + 1 - v)) := by
    rw [RDI, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    field_simp
  have h2 : ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * ((N.choose j : ℝ) * G (U φ lamL) j 1 *
      (π ^ (j + 1) * U φ lamL j ^ (N - j))) =
      ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * (w (U φ lamL) N j * π ^ (j + 1)) :=
    sum_congr rfl fun j _ => by rw [w]; ring
  rw [h1, h, h2]
  field_simp

noncomputable def vw (u : ℕ → ℝ) (N : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  (N.choose j : ℝ) * G u j 1 * ((1 - c) ^ (j + 1) * (c + (1 - c) * u j) ^ (N - j))

lemma RU_eq (φ : ℝ → ℝ) (mT lamL lamG c : ℝ) (N : ℕ) :
    RU (N + 1) φ mT lamL lamG c =
      lamG * mT * ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw (U φ lamL) N c j := by
  have h := (transfer φ lamL N (fun v => ((N + 1).choose v : ℝ) * c ^ v * (1 - c) ^ (N + 1 - v))
    (fun j => (1 - c) ^ (j + 1) * (c + (1 - c) * U φ lamL j) ^ (N - j)) (fun j hj => by
      have := binomial_transform (N + 1) (j + 1) (by omega) c (U φ lamL j)
      rw [Nat.add_sub_add_right] at this
      exact this)).2
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  have h1 : RU (N + 1) φ mT lamL lamG c = lamG * mT / ((N : ℝ) + 1) *
      ∑ v ∈ range (N + 1 + 1), ((N + 1).choose v : ℝ) * c ^ v * (1 - c) ^ (N + 1 - v) *
        (((N + 1 - v : ℕ) : ℝ) * mu φ lamL (N + 1 - v)) := by
    rw [RU, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    field_simp
  rw [h1, h]
  simp only [vw]
  field_simp

lemma vw_eq (u : ℕ → ℝ) (N : ℕ) (c : ℝ) (j : ℕ) :
    vw u N c j = (1 - c) * w (fun j => 1 - (1 - c) + (1 - c) * u j) N j := by
  have h := G_affine (1 - c) j u 1
  have e : 1 - (1 - c) + (1 - c) * 1 = 1 := by ring
  rw [e] at h
  have e2 : 1 - (1 - c) + (1 - c) * u j = c + (1 - c) * u j := by ring
  rw [vw, w, h, e2]
  ring

lemma vw_sum (u : ℕ → ℝ) (N : ℕ) (c : ℝ) : ∑ j ∈ range (N + 1), vw u N c j = 1 - c := by
  simp only [vw_eq]
  rw [← mul_sum, w_sum, mul_one]

lemma vw_moment (u : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N c j =
      (1 - c) * ((N : ℝ) + 1 - S (fun j => 1 - (1 - c) + (1 - c) * u j) N 1) := by
  rw [← sum_succ_w, mul_sum]
  exact sum_congr rfl fun j _ => by rw [vw_eq]; ring

noncomputable def Pf (u : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (N + 1), w u N j * x ^ (j + 1)

noncomputable def Ef (u : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * (w u N j * x ^ (j + 1))

lemma w_pos {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) {N j : ℕ}
    (hj : j ≤ N) : 0 < w u N j :=
  mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hj) (pow_pos (hu j) _))
    (G_pos j u hanti 1 hu1)

lemma w_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (hu1 : u 0 ≤ 1) (hanti : Antitone u) (N j : ℕ) :
    0 ≤ w u N j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hu j) _))
    (G_nonneg j u hanti 1 hu1)

lemma Pf_one (u : ℕ → ℝ) (N : ℕ) : Pf u N 1 = 1 := by
  simpa [Pf] using w_sum u N

lemma Pf_zero (u : ℕ → ℝ) (N : ℕ) : Pf u N 0 = 0 := by
  simp [Pf]

lemma Ef_zero (u : ℕ → ℝ) (N : ℕ) : Ef u N 0 = 0 := by
  simp [Ef]

lemma Ef_le {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Ef u N x ≤ (N : ℝ) + 1 := by
  calc Ef u N x ≤ ∑ j ∈ range (N + 1), ((N : ℝ) + 1) * w u N j := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ N := by have := mem_range.mp hj; omega
        have hw := (w_pos hu hu1 hanti hj').le
        have hxpow : x ^ (j + 1) ≤ 1 := pow_le_one₀ hx hx1
        have h1 : ((j : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj' 1
        calc ((j : ℝ) + 1) * (w u N j * x ^ (j + 1))
            ≤ ((j : ℝ) + 1) * (w u N j * 1) := by
              gcongr
          _ = ((j : ℝ) + 1) * w u N j := by ring
          _ ≤ ((N : ℝ) + 1) * w u N j := mul_le_mul_of_nonneg_right h1 hw
    _ = (N : ℝ) + 1 := by rw [← mul_sum, w_sum, mul_one]

lemma Ef_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ef u N x := by
  refine sum_nonneg fun j hj => ?_
  have hw := (w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)).le
  positivity

lemma Pf_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Pf u N x := by
  refine sum_nonneg fun j hj => ?_
  have hw := (w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)).le
  positivity

lemma Pf_le_one {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Pf u N x ≤ 1 := by
  calc Pf u N x ≤ ∑ j ∈ range (N + 1), w u N j := by
        refine sum_le_sum fun j hj => ?_
        have hw := (w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)).le
        have := pow_le_one₀ hx hx1 (n := j + 1)
        nlinarith
    _ = 1 := w_sum u N

lemma Pf_le_x {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : Pf u N x ≤ x := by
  have h : x = ∑ j ∈ range (N + 1), w u N j * x := by rw [← sum_mul, w_sum, one_mul]
  conv_rhs => rw [h]
  refine sum_le_sum fun j hj => ?_
  have hw := (w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)).le
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx hx1 (Nat.succ_ne_zero j)) hw

lemma Pf_lt {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) {N : ℕ}
    (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : Pf u N x < x := by
  have h : x = ∑ j ∈ range (N + 1), w u N j * x := by rw [← sum_mul, w_sum, one_mul]
  conv_rhs => rw [h]
  refine sum_lt_sum (fun j hj => ?_) ⟨1, mem_range.mpr (by omega), ?_⟩
  · have hw := w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx1.le (Nat.succ_ne_zero j)) hw.le
  · have hw := w_pos hu hu1 hanti hN
    refine mul_lt_mul_of_pos_left ?_ hw
    have := mul_lt_mul_of_pos_left hx1 hx
    simpa [pow_succ] using this

lemma Pf_pos {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 < x) : 0 < Pf u N x := by
  refine sum_pos (fun j hj => ?_) ⟨0, by simp⟩
  exact mul_pos (w_pos hu hu1 hanti (by have := mem_range.mp hj; omega)) (pow_pos hx _)

lemma Ef_strictMono {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : Ef u N x < Ef u N y := by
  refine sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj => ?_
  have hw := w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)
  have := pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero j)
  gcongr

lemma one_sub_Pf (u : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    1 - Pf u N x = ∑ j ∈ range (N + 1), w u N j * (1 - x ^ (j + 1)) := by
  have h := w_sum u N
  simp only [mul_sub, mul_one, sum_sub_distrib, h, Pf]

lemma log_mul_Ef_lt {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : -Real.log x * Ef u N x < 1 - Pf u N x := by
  rw [one_sub_Pf, Ef, mul_sum]
  refine sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj => ?_
  have hw := w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)
  set y := x ^ (j + 1) with hy
  have hy0 : 0 < y := pow_pos hx _
  have hy1 : y < 1 := pow_lt_one₀ hx.le hx1 (Nat.succ_ne_zero j)
  have hlog : Real.log y = ((j : ℝ) + 1) * Real.log x := by
    rw [hy, Real.log_pow]; push_cast; ring
  have h1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hy0) (by
    intro h; rw [inv_eq_one] at h; linarith)
  rw [Real.log_inv] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hy0
  rw [mul_sub, mul_inv_cancel₀ hy0.ne', mul_one, hlog] at h2
  calc -Real.log x * (((j : ℝ) + 1) * (w u N j * y)) =
        w u N j * (y * -(((j : ℝ) + 1) * Real.log x)) := by ring
    _ < w u N j * (1 - y) := mul_lt_mul_of_pos_left h2 hw

lemma one_sub_Pf_lt {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 - Pf u N x < -Real.log x * Ef u N 1 := by
  rw [one_sub_Pf, Ef, mul_sum]
  refine sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj => ?_
  have hw := w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)
  set y := x ^ (j + 1) with hy
  have hy0 : 0 < y := pow_pos hx _
  have hy1 : y < 1 := pow_lt_one₀ hx.le hx1 (Nat.succ_ne_zero j)
  have hlog : Real.log y = ((j : ℝ) + 1) * Real.log x := by
    rw [hy, Real.log_pow]; push_cast; ring
  have h1 := Real.log_lt_sub_one_of_pos hy0 hy1.ne
  rw [hlog] at h1
  calc w u N j * (1 - y) < w u N j * -(((j : ℝ) + 1) * Real.log x) :=
        mul_lt_mul_of_pos_left (by linarith) hw
    _ = -Real.log x * (((j : ℝ) + 1) * (w u N j * 1 ^ (j + 1))) := by rw [one_pow]; ring

lemma ratio_lt {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    (1 - Pf u N x) * -Real.log y < (1 - Pf u N y) * -Real.log x := by
  have hy := hx.trans hxy
  have hs : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy hy1)
  have hst : -Real.log y < -Real.log x := neg_lt_neg (Real.log_lt_log hx hxy)
  rw [one_sub_Pf, one_sub_Pf, sum_mul, sum_mul]
  refine sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj => ?_
  have hw := w_pos hu hu1 hanti (show j ≤ N by have := mem_range.mp hj; omega)
  rw [mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hw
  set s := -Real.log y
  set t := -Real.log x
  have ht : 0 < t := hs.trans hst
  have ex : x ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * -t) := by
    rw [Real.exp_nat_mul, neg_neg, Real.exp_log hx]
  have ey : y ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * -s) := by
    rw [Real.exp_nat_mul, neg_neg, Real.exp_log hy]
  have hne : ((j + 1 : ℕ) : ℝ) * -t ≠ 0 := by
    have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    exact (mul_neg_of_pos_of_neg this (by linarith)).ne
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (((j + 1 : ℕ) : ℝ) * -t)) (Set.mem_univ 0) hne
    (div_pos hs ht) (sub_pos.mpr ((div_lt_one ht).mpr hst)) (by ring)
  have e1 : (s / t) • (((j + 1 : ℕ) : ℝ) * -t) + (1 - s / t) • (0 : ℝ) =
      ((j + 1 : ℕ) : ℝ) * -s := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  rw [e1, ← ex, ← ey, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hconv
  have h1 := mul_lt_mul_of_pos_right hconv ht
  have e2 : (s / t * x ^ (j + 1) + (1 - s / t)) * t = s * x ^ (j + 1) + t - s := by
    field_simp; ring
  rw [e2] at h1
  linarith

lemma vw_moment_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N c j := by
  refine sum_nonneg fun j hj => ?_
  have hj' : j ≤ N := by have := mem_range.mp hj; omega
  have hg := (G_pos j u hanti 1 hu1).le
  have h1 : 0 ≤ 1 - c := by linarith
  have h2 : 0 ≤ c + (1 - c) * u j := add_nonneg hc (mul_nonneg h1 (hu j).le)
  rw [vw]; positivity

lemma vw_moment_le {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N c j ≤ (N : ℝ) + 1 := by
  calc ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N c j
      ≤ ∑ j ∈ range (N + 1), ((N : ℝ) + 1) * vw u N c j := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ N := by have := mem_range.mp hj; omega
        have hvw : 0 ≤ vw u N c j := by
          have hg := (G_pos j u hanti 1 hu1).le
          have h1 : 0 ≤ 1 - c := by linarith
          have h2 : 0 ≤ c + (1 - c) * u j := add_nonneg hc (mul_nonneg h1 (hu j).le)
          rw [vw]; positivity
        have hle : ((j : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj' 1
        nlinarith
    _ = ((N : ℝ) + 1) * (1 - c) := by rw [← mul_sum, vw_sum]
    _ ≤ (N : ℝ) + 1 := by nlinarith

lemma vac_strictAnti {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u) (N : ℕ)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N d j <
      ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * vw u N c j := by
  have hle1 : ∀ j, u j ≤ 1 := fun j => (hanti (Nat.zero_le j)).trans hu1.le
  have hA : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → Antitone (fun j => 1 - (1 - e) + (1 - e) * u j) := by
    intro e _ he1 i j hij
    have := mul_le_mul_of_nonneg_left (hanti hij) (sub_nonneg.mpr he1)
    simp only; linarith
  have hP : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → ∀ j, 0 ≤ 1 - (1 - e) + (1 - e) * u j := by
    intro e he he1 j
    have := mul_nonneg (sub_nonneg.mpr he1) (hu j).le
    linarith
  have hT : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → 1 - (1 - e) + (1 - e) * u 0 ≤ 1 := by
    intro e _ he1
    have := mul_le_mul_of_nonneg_left hu1.le (sub_nonneg.mpr he1)
    linarith
  have hc1 : c ≤ 1 := hcd.le.trans hd
  have hd0 : 0 ≤ d := hc.trans hcd.le
  have hS := S_mono N _ _ (hA c hc hc1) (hA d hd0 hd) (hP c hc hc1) (fun j => by
    have := mul_le_mul_of_nonneg_left (hle1 j) (sub_nonneg.mpr hcd.le)
    linarith) 1 (hT d hd0 hd)
  have hSc := S_le _ (hA c hc hc1) (hP c hc hc1) N 1 (hT c hc hc1)
  rw [one_pow, mul_one] at hSc
  rw [vw_moment, vw_moment]
  set Sc := S (fun j => 1 - (1 - c) + (1 - c) * u j) N 1
  set Sd := S (fun j => 1 - (1 - d) + (1 - d) * u j) N 1
  have h1 : (1 - d) * ((N : ℝ) + 1 - Sd) ≤ (1 - d) * ((N : ℝ) + 1 - Sc) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (1 - d) * ((N : ℝ) + 1 - Sc) < (1 - c) * ((N : ℝ) + 1 - Sc) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

/-! ### Section 3: Unconditional mixed-household-size threshold theory -/

/-- Distribution of the number of housemates `M` of a uniformly sampled individual
(`P(M = m) = (m + 1) P(H = m + 1) / E[H]`), with finite mean and positive mass on `m ≥ 1`. -/
structure HousemateLaw where
  pmf : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ pmf m
  summable_pmf : Summable pmf
  sum_one : ∑' m, pmf m = 1
  summable_mean : Summable (fun m : ℕ => (m : ℝ) * pmf m)
  has_pos : ∃ m : ℕ, 1 ≤ m ∧ 0 < pmf m

lemma HousemateLaw.summable_succ (M : HousemateLaw) :
    Summable (fun m : ℕ => M.pmf m * ((m : ℝ) + 1)) := by
  have h : (fun m : ℕ => M.pmf m * ((m : ℝ) + 1)) = fun m : ℕ => (m : ℝ) * M.pmf m + M.pmf m := by
    ext m; ring
  rw [h]
  exact M.summable_mean.add M.summable_pmf

lemma HousemateLaw.pmf_le_one (M : HousemateLaw) (m : ℕ) : M.pmf m ≤ 1 := by
  rw [← M.sum_one]
  exact M.summable_pmf.le_tsum m (fun k _ => M.nonneg k)

/-- Population-level surviving susceptible fraction `p(π)` after a first epidemic. -/
noncomputable def mixedSurv (M : HousemateLaw) (φ : ℝ → ℝ) (lamL π : ℝ) : ℝ :=
  ∑' m, M.pmf m * (1 - infectedFrac (m + 1) φ lamL π)

/-- Population-level disease-induced threshold parameter `R_DI(π)`. -/
noncomputable def mixedRDI (M : HousemateLaw) (φ : ℝ → ℝ) (mT lamL lamG π : ℝ) : ℝ :=
  ∑' m, M.pmf m * RDI (m + 1) φ mT lamL lamG π

/-- Population-level post-vaccination threshold parameter `R_U(c)` under uniform
individual vaccination of fraction `c`. -/
noncomputable def mixedRU (M : HousemateLaw) (φ : ℝ → ℝ) (mT lamL lamG c : ℝ) : ℝ :=
  ∑' m, M.pmf m * RU (m + 1) φ mT lamL lamG c

/-- Population-level basic household reproduction number `R_*`. -/
noncomputable def mixedRstar (M : HousemateLaw) (φ : ℝ → ℝ) (mT lamL lamG : ℝ) : ℝ :=
  ∑' m, M.pmf m * Rstar (m + 1) φ mT lamL lamG

/-- `F^{(k)}(x) / k! = ∑_{m ≥ k} C(m, k) P(M = m) x^{m - k}`. -/
noncomputable def pgfDeriv (M : HousemateLaw) (k : ℕ) (x : ℝ) : ℝ :=
  ∑' j, M.pmf (j + k) * ((j + k).choose k : ℝ) * x ^ j

/-- Disease-induced ancestor-size weight `D_{k+1}(π)`. -/
noncomputable def mixedD (M : HousemateLaw) (u : ℕ → ℝ) (π : ℝ) (k : ℕ) : ℝ :=
  G u k 1 * π ^ (k + 1) * pgfDeriv M k (u k)

/-- Vaccine-induced ancestor-size weight `U_{k+1}(p)`. -/
noncomputable def mixedU (M : HousemateLaw) (u : ℕ → ℝ) (p : ℝ) (k : ℕ) : ℝ :=
  G u k 1 * p ^ (k + 1) * pgfDeriv M k (1 - p + p * u k)

/-- Unconditional existence, uniqueness, and `hC < h̃_D` for a mixed household law. -/
def MixedHerdGt (M : HousemateLaw) (φ : ℝ → ℝ) (mT lamL lamG : ℝ) : Prop :=
  ∃ hC κHat πHat : ℝ,
    (hC ∈ Set.Ioo (0 : ℝ) 1 ∧ mixedRU M φ mT lamL lamG hC = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, mixedRU M φ mT lamL lamG c = 1 → c = hC) ∧
    (κHat ∈ Set.Ioo (1 / mixedRstar M φ mT lamL lamG) 1 ∧
      πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      πHat = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL πHat))) ∧
      (∀ π ∈ Set.Ioo (0 : ℝ) 1,
        π = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL π))) → π = πHat) ∧
      mixedRDI M φ mT lamL lamG πHat = 1 ∧
      ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ π ∈ Set.Ioo (0 : ℝ) 1,
        π = Real.exp (-(κ * lamG * mT * (1 - mixedSurv M φ lamL π))) →
        mixedRDI M φ mT lamL lamG π = 1 → κ = κHat ∧ π = πHat) ∧
    1 - mixedSurv M φ lamL πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
    hC < 1 - mixedSurv M φ lamL πHat

/-- Unconditional existence, uniqueness, and `h̃_D < hC` for a mixed household law. -/
def MixedHerdLt (M : HousemateLaw) (φ : ℝ → ℝ) (mT lamL lamG : ℝ) : Prop :=
  ∃ hC κHat πHat : ℝ,
    (hC ∈ Set.Ioo (0 : ℝ) 1 ∧ mixedRU M φ mT lamL lamG hC = 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, mixedRU M φ mT lamL lamG c = 1 → c = hC) ∧
    (κHat ∈ Set.Ioo (1 / mixedRstar M φ mT lamL lamG) 1 ∧
      πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      πHat = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL πHat))) ∧
      (∀ π ∈ Set.Ioo (0 : ℝ) 1,
        π = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL π))) → π = πHat) ∧
      mixedRDI M φ mT lamL lamG πHat = 1 ∧
      ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ π ∈ Set.Ioo (0 : ℝ) 1,
        π = Real.exp (-(κ * lamG * mT * (1 - mixedSurv M φ lamL π))) →
        mixedRDI M φ mT lamL lamG π = 1 → κ = κHat ∧ π = πHat) ∧
    1 - mixedSurv M φ lamL πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - mixedSurv M φ lamL πHat < hC

lemma tsum_shift_eq {g : ℕ → ℝ} (k : ℕ) (hs : Summable (fun m : ℕ => if k ≤ m then g m else 0)) :
    (∑' m : ℕ, if k ≤ m then g m else 0) = ∑' j : ℕ, g (j + k) := by
  rw [← hs.sum_add_tsum_nat_add k]
  rw [sum_eq_zero (fun m hm => by
    have := mem_range.mp hm
    simp [show ¬ k ≤ m by omega]), zero_add]
  exact tsum_congr fun j => by simp

lemma tsum_mixed_factor {M : HousemateLaw} {u : ℕ → ℝ} {c : ℕ → ℝ} {x : ℕ → ℝ} {wt : ℕ → ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 ≤ x k)
    (_hu : ∀ j, 0 < u j) (hu1 : u 0 < 1) (hanti : Antitone u)
    (hrow_sum : Summable (fun m : ℕ => M.pmf m * ∑ k ∈ range (m + 1),
      wt k * ((m.choose k : ℝ) * G u k 1 * c k * x k ^ (m - k)))) :
    Summable (fun k : ℕ => wt k * (G u k 1 * c k * pgfDeriv M k (x k))) ∧
    (∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1),
      wt k * ((m.choose k : ℝ) * G u k 1 * c k * x k ^ (m - k))) =
    ∑' k : ℕ, wt k * (G u k 1 * c k * pgfDeriv M k (x k)) := by
  let f : ℕ → ℕ → ℝ := fun m k => M.pmf m * (wt k * ((m.choose k : ℝ) * G u k 1 * c k * x k ^ (m - k)))
  have hfnn : ∀ m k, 0 ≤ f m k := fun m k => by
    dsimp [f]
    have hpmf := M.nonneg m
    have hg := (G_pos k u hanti 1 hu1).le
    have h1 := hwt k; have h2 := hc k; have h3 := hx k
    positivity
  have hrow : ∀ m, (∑ k ∈ range (m + 1), f m k) =
      M.pmf m * ∑ k ∈ range (m + 1), wt k * ((m.choose k : ℝ) * G u k 1 * c k * x k ^ (m - k)) := by
    intro m; rw [mul_sum]
  have hs : Summable (fun m => ∑ k ∈ range (m + 1), f m k) := by
    simpa only [hrow] using hrow_sum
  let g : ℕ × ℕ → ℝ := fun p => if p.2 ≤ p.1 then f p.1 p.2 else 0
  have hgnn : ∀ p, 0 ≤ g p := fun p => by
    dsimp [g]; split_ifs <;> [exact hfnn p.1 p.2; exact le_rfl]
  have hgrow : ∀ m, (∑' k, g (m, k)) = ∑ k ∈ range (m + 1), f m k := fun m => by
    rw [tsum_eq_sum (s := range (m + 1))]
    · refine sum_congr rfl fun k hk => by simp [g, Nat.le_of_lt_succ (mem_range.mp hk)]
    · intro k hk
      rw [mem_range, not_lt] at hk
      simp [g, show ¬ k ≤ m by omega]
  have hprod : Summable g := by
    rw [summable_prod_of_nonneg hgnn]
    refine ⟨fun m => summable_of_ne_finset_zero (s := range (m + 1)) fun k hk => by
      rw [mem_range, not_lt] at hk; simp [g, show ¬ k ≤ m by omega], ?_⟩
    simpa only [hgrow] using hs
  have hprod_swap : Summable (fun p : ℕ × ℕ => g p.swap) :=
    hprod.comp_injective Prod.swap_injective
  have hswapped := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => g p.swap) (fun p => hgnn p.swap)).mp hprod_swap
  have hcol_g : ∀ k : ℕ, (∑' m : ℕ, g (m, k)) = wt k * (G u k 1 * c k * pgfDeriv M k (x k)) := by
    intro k
    have hsk : Summable (fun m : ℕ => if k ≤ m then f m k else 0) := hswapped.1 k
    change (∑' m : ℕ, if k ≤ m then f m k else 0) = _
    rw [tsum_shift_eq (g := fun m => f m k) k hsk]
    simp only [f, Nat.add_sub_cancel, pgfDeriv]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j => by ring
  refine ⟨hswapped.2.congr fun k => hcol_g k, ?_⟩
  calc ∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1), wt k * ((m.choose k : ℝ) * G u k 1 * c k * x k ^ (m - k))
      = ∑' m : ℕ, ∑' k : ℕ, g (m, k) := tsum_congr fun m => by rw [← hrow m, ← hgrow m]
    _ = ∑' p : ℕ × ℕ, g p := hprod.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, g p.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
    _ = ∑' k : ℕ, ∑' m : ℕ, g (m, k) := hprod_swap.tsum_prod
    _ = ∑' k : ℕ, wt k * (G u k 1 * c k * pgfDeriv M k (x k)) := tsum_congr hcol_g

lemma mixed_D_identities (M : HousemateLaw) {φ : ℝ → ℝ} {mT lamL lamG π : ℝ}
    (h0 : φ 0 = 1) (hu : ∀ j, 0 < U φ lamL j) (hu1 : U φ lamL 0 < 1) (hanti : Antitone (U φ lamL))
    (hπ : 0 ≤ π) (hπ1 : π ≤ 1) :
    Summable (mixedD M (U φ lamL) π) ∧
    mixedSurv M φ lamL π = ∑' k : ℕ, mixedD M (U φ lamL) π k ∧
    Summable (fun k : ℕ => ((k : ℝ) + 1) * mixedD M (U φ lamL) π k) ∧
    mixedRDI M φ mT lamL lamG π = lamG * mT * ∑' k : ℕ, ((k : ℝ) + 1) * mixedD M (U φ lamL) π k := by
  set u := U φ lamL
  have hrow1 : Summable (fun m : ℕ => M.pmf m * ∑ k ∈ range (m + 1),
      (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) M.summable_pmf
    · refine mul_nonneg (M.nonneg m) (sum_nonneg fun k _ => ?_)
      have := (G_pos k u hanti 1 hu1).le; have := (hu k).le; positivity
    · have heq : ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k)) =
          Pf u m π := sum_congr rfl fun k _ => by rw [w]; ring
      rw [heq]
      have := Pf_le_one hu hu1 hanti m hπ hπ1
      have := M.nonneg m
      nlinarith
  have h1 := tsum_mixed_factor (M := M) (u := u) (wt := fun _ => 1) (c := fun k => π ^ (k + 1))
    (x := u) (fun _ => zero_le_one) (fun k => pow_nonneg hπ _) (fun k => (hu k).le) hu hu1 hanti hrow1
  have hrow2 : Summable (fun m : ℕ => M.pmf m * ∑ k ∈ range (m + 1),
      ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) M.summable_succ
    · refine mul_nonneg (M.nonneg m) (sum_nonneg fun k _ => ?_)
      have := (G_pos k u hanti 1 hu1).le; have := (hu k).le; positivity
    · have heq : ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k)) =
          Ef u m π := sum_congr rfl fun k _ => by rw [w]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hπ hπ1) (M.nonneg m)
  have h2 := tsum_mixed_factor (M := M) (u := u) (wt := fun k : ℕ => (k : ℝ) + 1) (c := fun k => π ^ (k + 1))
    (x := u) (fun k => by positivity) (fun k => pow_nonneg hπ _) (fun k => (hu k).le) hu hu1 hanti hrow2
  refine ⟨h1.1.congr fun k => by simp [mixedD], ?_, h2.1.congr fun k => by simp [mixedD], ?_⟩
  · calc mixedSurv M φ lamL π
        = ∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k)) := by
          refine tsum_congr fun m => ?_
          rw [infectedFrac_eq φ lamL π m h0, sub_sub_cancel]
          congr 1; refine sum_congr rfl fun k _ => by rw [w]; ring
      _ = ∑' k : ℕ, mixedD M u π k := by rw [h1.2]; exact tsum_congr fun k => by simp [mixedD]
  · calc mixedRDI M φ mT lamL lamG π
        = ∑' m : ℕ, (lamG * mT) * (M.pmf m * ∑ k ∈ range (m + 1),
            ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k))) := by
          refine tsum_congr fun m => ?_
          rw [RDI_eq φ mT lamL lamG π m]
          have : ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * (w u m k * π ^ (k + 1)) =
              ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k)) :=
            sum_congr rfl fun k _ => by rw [w]; ring
          rw [this]; ring
      _ = lamG * mT * ∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1),
            ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * π ^ (k + 1) * u k ^ (m - k)) := tsum_mul_left
      _ = lamG * mT * ∑' k : ℕ, ((k : ℝ) + 1) * mixedD M u π k := by
          rw [h2.2]; rfl

lemma mixed_U_identities (M : HousemateLaw) {φ : ℝ → ℝ} {mT lamL lamG p : ℝ}
    (hu : ∀ j, 0 < U φ lamL j) (hu1 : U φ lamL 0 < 1) (hanti : Antitone (U φ lamL))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Summable (mixedU M (U φ lamL) p) ∧
    (∑' k : ℕ, mixedU M (U φ lamL) p k) = p ∧
    Summable (fun k : ℕ => ((k : ℝ) + 1) * mixedU M (U φ lamL) p k) ∧
    mixedRU M φ mT lamL lamG (1 - p) = lamG * mT * ∑' k : ℕ, ((k : ℝ) + 1) * mixedU M (U φ lamL) p k := by
  set u := U φ lamL
  have hxnn : ∀ k, 0 ≤ 1 - p + p * u k := fun k => add_nonneg (by linarith) (mul_nonneg hp (hu k).le)
  have hrow1 : Summable (fun m : ℕ => M.pmf m * ∑ k ∈ range (m + 1),
      (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) M.summable_pmf
    · refine mul_nonneg (M.nonneg m) (sum_nonneg fun k _ => ?_)
      have := (G_pos k u hanti 1 hu1).le; have := hxnn k; positivity
    · have heq : ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) = p := by
        have h1 : ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) =
            ∑ k ∈ range (m + 1), vw u m (1 - p) k :=
          sum_congr rfl fun k _ => by rw [vw, sub_sub_cancel]; ring
        rw [h1, vw_sum, sub_sub_cancel]
      rw [heq]; have := M.nonneg m; nlinarith
  have h1 := tsum_mixed_factor (M := M) (u := u) (wt := fun _ => 1) (c := fun k => p ^ (k + 1))
    (x := fun k => 1 - p + p * u k) (fun _ => zero_le_one) (fun k => pow_nonneg hp _) hxnn hu hu1 hanti hrow1
  have hrow2 : Summable (fun m : ℕ => M.pmf m * ∑ k ∈ range (m + 1),
      ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k))) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) M.summable_succ
    · refine mul_nonneg (M.nonneg m) (sum_nonneg fun k _ => ?_)
      have := (G_pos k u hanti 1 hu1).le; have := hxnn k; positivity
    · have heq : ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) =
          ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * vw u m (1 - p) k :=
        sum_congr rfl fun k _ => by rw [vw, sub_sub_cancel]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (vw_moment_le hu hu1 hanti m (by linarith) (by linarith)) (M.nonneg m)
  have h2 := tsum_mixed_factor (M := M) (u := u) (wt := fun k : ℕ => (k : ℝ) + 1) (c := fun k => p ^ (k + 1))
    (x := fun k => 1 - p + p * u k) (fun k => by positivity) (fun k => pow_nonneg hp _) hxnn hu hu1 hanti hrow2
  refine ⟨h1.1.congr fun k => by simp [mixedU], ?_, h2.1.congr fun k => by simp [mixedU], ?_⟩
  · have h1eq : (∑' k : ℕ, mixedU M u p k) = ∑' k : ℕ, 1 * (G u k 1 * p ^ (k + 1) * pgfDeriv M k (1 - p + p * u k)) :=
      tsum_congr fun k => by simp [mixedU]
    rw [h1eq, ← h1.2]
    calc ∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k))
        = ∑' m : ℕ, M.pmf m * p := by
          refine tsum_congr fun m => ?_
          congr 1
          have h1 : ∑ k ∈ range (m + 1), (1 : ℝ) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) =
              ∑ k ∈ range (m + 1), vw u m (1 - p) k :=
            sum_congr rfl fun k _ => by rw [vw, sub_sub_cancel]; ring
          rw [h1, vw_sum, sub_sub_cancel]
      _ = (∑' m : ℕ, M.pmf m) * p := tsum_mul_right
      _ = p := by rw [M.sum_one, one_mul]
  · calc mixedRU M φ mT lamL lamG (1 - p)
        = ∑' m : ℕ, (lamG * mT) * (M.pmf m * ∑ k ∈ range (m + 1),
            ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k))) := by
          refine tsum_congr fun m => ?_
          rw [RU_eq φ mT lamL lamG (1 - p) m]
          have : ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * vw u m (1 - p) k =
              ∑ k ∈ range (m + 1), ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) :=
            sum_congr rfl fun k _ => by rw [vw, sub_sub_cancel]; ring
          rw [this]; ring
      _ = lamG * mT * ∑' m : ℕ, M.pmf m * ∑ k ∈ range (m + 1),
            ((k : ℝ) + 1) * ((m.choose k : ℝ) * G u k 1 * p ^ (k + 1) * (1 - p + p * u k) ^ (m - k)) := tsum_mul_left
      _ = lamG * mT * ∑' k : ℕ, ((k : ℝ) + 1) * mixedU M u p k := by
          rw [h2.2]; rfl

/-- Core existence, uniqueness, and equal-mass comparison theorem for arbitrary `HousemateLaw`. -/
theorem mixed_exists_unique (M : HousemateLaw) {φ : ℝ → ℝ} {mT lamL lamG : ℝ}
    (h0 : φ 0 = 1) (hu : ∀ j, 0 < U φ lamL j) (hu1 : U φ lamL 0 < 1) (hanti : Antitone (U φ lamL))
    (ha : 0 < lamG * mT) (hR : 1 < mixedRstar M φ mT lamL lamG) :
    ∃ hC κHat πHat : ℝ,
      (hC ∈ Set.Ioo (0 : ℝ) 1 ∧ mixedRU M φ mT lamL lamG hC = 1 ∧
        ∀ c ∈ Set.Ioo (0 : ℝ) 1, mixedRU M φ mT lamL lamG c = 1 → c = hC) ∧
      (κHat ∈ Set.Ioo (1 / mixedRstar M φ mT lamL lamG) 1 ∧
        πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
        πHat = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL πHat))) ∧
        (∀ π ∈ Set.Ioo (0 : ℝ) 1,
          π = Real.exp (-(κHat * lamG * mT * (1 - mixedSurv M φ lamL π))) → π = πHat) ∧
        mixedRDI M φ mT lamL lamG πHat = 1 ∧
        ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ π ∈ Set.Ioo (0 : ℝ) 1,
          π = Real.exp (-(κ * lamG * mT * (1 - mixedSurv M φ lamL π))) →
          mixedRDI M φ mT lamL lamG π = 1 → κ = κHat ∧ π = πHat) ∧
      0 < mixedSurv M φ lamL πHat ∧ mixedSurv M φ lamL πHat < πHat ∧
      1 - mixedSurv M φ lamL πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
      (mixedRU M φ mT lamL lamG (1 - mixedSurv M φ lamL πHat) < 1 →
        hC < 1 - mixedSurv M φ lamL πHat) ∧
      (1 < mixedRU M φ mT lamL lamG (1 - mixedSurv M φ lamL πHat) →
        1 - mixedSurv M φ lamL πHat < hC) := by
  set u := U φ lamL
  set a := lamG * mT
  have hS_eq : ∀ x, mixedSurv M φ lamL x = ∑' m, M.pmf m * Pf u m x := fun x =>
    tsum_congr fun m => by rw [infectedFrac_eq φ lamL x m h0, sub_sub_cancel]; rfl
  have hD_eq : ∀ x, mixedRDI M φ mT lamL lamG x = ∑' m, M.pmf m * (a * Ef u m x) := fun x =>
    tsum_congr fun m => by rw [RDI_eq φ mT lamL lamG x m]; rfl
  have hV_eq : ∀ c, mixedRU M φ mT lamL lamG c =
      ∑' m, M.pmf m * (a * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw u m c j) := fun c =>
    tsum_congr fun m => by rw [RU_eq φ mT lamL lamG c m]
  have hRs_eq : mixedRstar M φ mT lamL lamG = mixedRDI M φ mT lamL lamG 1 := by
    rw [mixedRstar, hD_eq]
    refine tsum_congr fun m => ?_
    congr 1
    have hE1 : Ef u m 1 = mu φ lamL (m + 1) := by
      rw [mu_succ, ← sum_succ_w, Ef]
      exact sum_congr rfl fun j _ => by rw [one_pow, mul_one]
    rw [Rstar, hE1]; ring
  -- Summability helpers on [0, 1]
  have hDsumm : ∀ x ∈ Set.Icc (0 : ℝ) 1, Summable (fun m => M.pmf m * (a * Ef u m x)) := fun x hx =>
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (mul_nonneg ha.le (Ef_nonneg hu hu1 hanti m hx.1)))
      (fun m => by
        have := mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hx.1 hx.2) ha.le
        have := mul_le_mul_of_nonneg_left this (M.nonneg m)
        linarith)
      (M.summable_succ.mul_left a)
  have hVsumm : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun m => M.pmf m * (a * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw u m c j)) := fun c hc =>
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (mul_nonneg ha.le (vw_moment_nonneg hu hu1 hanti m hc.1 hc.2)))
      (fun m => by
        have := mul_le_mul_of_nonneg_left (vw_moment_le hu hu1 hanti m hc.1 hc.2) ha.le
        have := mul_le_mul_of_nonneg_left this (M.nonneg m)
        linarith)
      (M.summable_succ.mul_left a)
  have hPsumm : ∀ x ∈ Set.Icc (0 : ℝ) 1, Summable (fun m => M.pmf m * Pf u m x) := fun x hx =>
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (Pf_nonneg hu hu1 hanti m hx.1))
      (fun m => by
        have := Pf_le_one hu hu1 hanti m hx.1 hx.2
        have := M.nonneg m; nlinarith)
      M.summable_pmf
  -- Continuity on [0, 1] via continuousOn_tsum
  have hVcont : ContinuousOn (fun c => mixedRU M φ mT lamL lamG c) (Set.Icc 0 1) := by
    have : ContinuousOn (fun c => ∑' m, M.pmf m * (a * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw u m c j)) (Set.Icc 0 1) := by
      refine continuousOn_tsum (fun m => by simp only [vw]; fun_prop) (M.summable_succ.mul_left a) ?_
      intro m c hc
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (mul_nonneg ha.le (vw_moment_nonneg hu hu1 hanti m hc.1 hc.2)))]
      have := mul_le_mul_of_nonneg_left (vw_moment_le hu hu1 hanti m hc.1 hc.2) ha.le
      have := mul_le_mul_of_nonneg_left this (M.nonneg m)
      linarith
    exact this.congr fun c _ => hV_eq c
  have hDcont : ContinuousOn (fun x => mixedRDI M φ mT lamL lamG x) (Set.Icc 0 1) := by
    have : ContinuousOn (fun x => ∑' m, M.pmf m * (a * Ef u m x)) (Set.Icc 0 1) := by
      refine continuousOn_tsum (fun m => by simp only [Ef]; fun_prop) (M.summable_succ.mul_left a) ?_
      intro m x hx
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (mul_nonneg ha.le (Ef_nonneg hu hu1 hanti m hx.1)))]
      have := mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hx.1 hx.2) ha.le
      have := mul_le_mul_of_nonneg_left this (M.nonneg m)
      linarith
    exact this.congr fun x _ => hD_eq x
  -- Strict monotonicity
  have hVanti : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 →
      mixedRU M φ mT lamL lamG d < mixedRU M φ mT lamL lamG c := by
    intro c d hc hcd hd
    rw [hV_eq, hV_eq]
    obtain ⟨m₀, _, hm₀⟩ := M.has_pos
    exact (hVsumm d ⟨hc.trans hcd.le, hd⟩).tsum_lt_tsum (i := m₀)
      (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (vac_strictAnti hu hu1 hanti m hc hcd hd).le ha.le) (M.nonneg m))
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (vac_strictAnti hu hu1 hanti m₀ hc hcd hd) ha) hm₀)
      (hVsumm c ⟨hc, hcd.le.trans hd⟩)
  have hDmono : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
      mixedRDI M φ mT lamL lamG x < mixedRDI M φ mT lamL lamG y := by
    intro x y hx hxy hy
    rw [hD_eq, hD_eq]
    obtain ⟨m₀, _, hm₀⟩ := M.has_pos
    exact (hDsumm x ⟨hx, hxy.le.trans hy⟩).tsum_lt_tsum (i := m₀)
      (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Ef_strictMono hu hu1 hanti m hx hxy).le ha.le) (M.nonneg m))
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        (Ef_strictMono hu hu1 hanti m₀ hx hxy) ha) hm₀)
      (hDsumm y ⟨hx.trans hxy.le, hy⟩)
  -- Endpoints and IVT for hC and πHat
  have hV0 : mixedRU M φ mT lamL lamG 0 = mixedRstar M φ mT lamL lamG := by
    rw [hRs_eq, hV_eq, hD_eq]
    refine tsum_congr fun m => ?_
    congr 2; rw [Ef]; refine sum_congr rfl fun j _ => ?_
    rw [vw, w, sub_zero, one_pow, one_mul, zero_add, one_mul]; ring
  have hV1 : mixedRU M φ mT lamL lamG 1 = 0 := by
    rw [hV_eq]; simp [vw]
  have hD0 : mixedRDI M φ mT lamL lamG 0 = 0 := by
    rw [hD_eq]; simp [Ef_zero]
  obtain ⟨hC, hCmem, hCeq⟩ := intermediate_value_Ioo' (zero_le_one' ℝ) hVcont
    (show (1 : ℝ) ∈ Set.Ioo (mixedRU M φ mT lamL lamG 1) (mixedRU M φ mT lamL lamG 0) by
      rw [hV0, hV1]; exact ⟨one_pos, hR⟩)
  dsimp only at hCeq
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hDcont
    (show (1 : ℝ) ∈ Set.Ioo (mixedRDI M φ mT lamL lamG 0) (mixedRDI M φ mT lamL lamG 1) by
      rw [hD0, ← hRs_eq]; exact ⟨one_pos, hR⟩)
  dsimp only at hxeq
  obtain ⟨hx0, hx1⟩ := hxmem
  -- 0 < p < x
  obtain ⟨m₀, hm₀1, hm₀pos⟩ := M.has_pos
  have hPx_pos : 0 < mixedSurv M φ lamL x := by
    rw [hS_eq]
    exact lt_of_lt_of_le (mul_pos hm₀pos (Pf_pos hu hu1 hanti m₀ hx0))
      ((hPsumm x ⟨hx0.le, hx1.le⟩).le_tsum m₀ fun m _ =>
        mul_nonneg (M.nonneg m) (Pf_nonneg hu hu1 hanti m hx0.le))
  have hPx_lt : mixedSurv M φ lamL x < x := by
    rw [hS_eq]
    calc ∑' m, M.pmf m * Pf u m x
        < ∑' m, M.pmf m * x := (hPsumm x ⟨hx0.le, hx1.le⟩).tsum_lt_tsum (i := m₀)
          (fun m => mul_le_mul_of_nonneg_left (Pf_le_x hu hu1 hanti m hx0.le hx1.le) (M.nonneg m))
          (mul_lt_mul_of_pos_left (Pf_lt hu hu1 hanti hm₀1 hx0 hx1) hm₀pos)
          (M.summable_pmf.mul_right x)
      _ = x := by rw [tsum_mul_right, M.sum_one, one_mul]
  have hz : 0 < 1 - mixedSurv M φ lamL x := by linarith
  have haz : 0 < a * (1 - mixedSurv M φ lamL x) := mul_pos ha hz
  have hl : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
  have h1subP : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      1 - mixedSurv M φ lamL y = ∑' m, M.pmf m * (1 - Pf u m y) := by
    intro y hy
    rw [hS_eq, ← M.sum_one, ← M.summable_pmf.tsum_sub (hPsumm y hy)]
    exact tsum_congr fun m => by rw [M.sum_one]; ring
  have hlog_mul : -Real.log x * mixedRDI M φ mT lamL lamG x < a * (1 - mixedSurv M φ lamL x) := by
    rw [hD_eq, h1subP x ⟨hx0.le, hx1.le⟩, ← tsum_mul_left, ← tsum_mul_left]
    exact ((hDsumm x ⟨hx0.le, hx1.le⟩).mul_left (-Real.log x)).tsum_lt_tsum (i := m₀)
      (fun m => by
        have := mul_lt_mul_of_pos_left (log_mul_Ef_lt hu hu1 hanti m hx0 hx1) ha
        have := mul_le_mul_of_nonneg_left this.le (M.nonneg m)
        linarith)
      (by
        have := mul_lt_mul_of_pos_left (log_mul_Ef_lt hu hu1 hanti m₀ hx0 hx1) ha
        have := mul_lt_mul_of_pos_left this hm₀pos
        linarith)
      ((M.summable_pmf.sub (hPsumm x ⟨hx0.le, hx1.le⟩)).congr (fun m => by ring) |>.mul_left a)
  have h1sub_lt : a * (1 - mixedSurv M φ lamL x) < -Real.log x * mixedRstar M φ mT lamL lamG := by
    rw [hRs_eq, hD_eq, h1subP x ⟨hx0.le, hx1.le⟩, ← tsum_mul_left, ← tsum_mul_left]
    exact ((M.summable_pmf.sub (hPsumm x ⟨hx0.le, hx1.le⟩)).congr (fun m => by ring) |>.mul_left a).tsum_lt_tsum (i := m₀)
      (fun m => by
        have := mul_lt_mul_of_pos_left (one_sub_Pf_lt hu hu1 hanti m hx0 hx1) ha
        have := mul_le_mul_of_nonneg_left this.le (M.nonneg m)
        linarith)
      (by
        have := mul_lt_mul_of_pos_left (one_sub_Pf_lt hu hu1 hanti m₀ hx0 hx1) ha
        have := mul_lt_mul_of_pos_left this hm₀pos
        linarith)
      ((hDsumm 1 ⟨zero_le_one, le_rfl⟩).mul_left (-Real.log x))
  have hratio : ∀ y z : ℝ, 0 < y → y < z → z < 1 →
      (1 - mixedSurv M φ lamL y) * -Real.log z < (1 - mixedSurv M φ lamL z) * -Real.log y := by
    intro y z hy hyz hz1
    have hz0 := hy.trans hyz
    rw [h1subP y ⟨hy.le, (hyz.trans hz1).le⟩, h1subP z ⟨hz0.le, hz1.le⟩,
      ← tsum_mul_right, ← tsum_mul_right]
    exact (((M.summable_pmf.sub (hPsumm y ⟨hy.le, (hyz.trans hz1).le⟩)).congr (fun m => by ring)).mul_right (-Real.log z)).tsum_lt_tsum (i := m₀)
      (fun m => by
        have := mul_le_mul_of_nonneg_left (ratio_lt hu hu1 hanti m hy hyz hz1).le (M.nonneg m)
        linarith)
      (by
        have := mul_lt_mul_of_pos_left (ratio_lt hu hu1 hanti m₀ hy hyz hz1) hm₀pos
        linarith)
      (((M.summable_pmf.sub (hPsumm z ⟨hz0.le, hz1.le⟩)).congr (fun m => by ring)).mul_right (-Real.log y))
  have hfix : ∀ K y : ℝ, 0 < y →
      (y = Real.exp (-(K * lamG * mT * (1 - mixedSurv M φ lamL y))) ↔
        -Real.log y = K * a * (1 - mixedSurv M φ lamL y)) := by
    intro K y hy
    have e : K * lamG * mT * (1 - mixedSurv M φ lamL y) = K * a * (1 - mixedSurv M φ lamL y) := by
      rw [show a = lamG * mT from rfl]; ring
    rw [e]
    constructor
    · intro h; have h' := congrArg Real.log h; rw [Real.log_exp] at h'; linarith
    · intro h; rw [← h, neg_neg, Real.exp_log hy]
  set κHat := -Real.log x / (a * (1 - mixedSurv M φ lamL x))
  have hxK : -Real.log x = κHat * a * (1 - mixedSurv M φ lamL x) := by
    simp only [κHat]; rw [mul_assoc, div_mul_cancel₀ _ haz.ne']
  refine ⟨hC, κHat, x, ⟨hCmem, hCeq, ?_⟩, ⟨⟨?_, ?_⟩, ⟨hx0, hx1⟩, (hfix κHat x hx0).mpr hxK, ?_, hxeq, ?_⟩,
    hPx_pos, hPx_lt, ⟨hz, by linarith⟩, ?_, ?_⟩
  · intro c hc hceq
    rcases lt_trichotomy c hC with h | h | h
    · have := hVanti c hC hc.1.le h hCmem.2.le
      rw [hceq, hCeq] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hVanti hC c hCmem.1.le h hc.2.le
      rw [hceq, hCeq] at this; exact absurd this (lt_irrefl _)
  · simp only [κHat]
    rw [div_lt_div_iff₀ (by linarith) haz, one_mul]; exact h1sub_lt
  · simp only [κHat]
    rw [div_lt_one haz]
    have h1 := hlog_mul
    rw [hxeq, mul_one] at h1
    exact h1
  · intro y hy heq
    have ey := (hfix κHat y hy.1).mp heq
    rcases lt_trichotomy y x with h | h | h
    · have := hratio y x hy.1 h hx1
      rw [ey, hxK] at this; exact absurd this (by rw [not_lt]; exact le_of_eq (by ring))
    · exact h
    · have := hratio x y hx0 h hy.2
      rw [hxK, ey] at this; exact absurd this (by rw [not_lt]; exact le_of_eq (by ring))
  · intro K _ y hy heq hy1
    have hyx : y = x := by
      have hinj := hy1.trans hxeq.symm
      rcases lt_trichotomy y x with h | h | h
      · exact absurd hinj (hDmono y x hy.1.le h hx1.le).ne
      · exact h
      · exact absurd hinj (hDmono x y hx0.le h hy.2.le).ne'
    refine ⟨?_, hyx⟩
    rw [hyx] at heq
    have h1 := (hfix K x hx0).mp heq
    simp only [κHat]; rw [eq_div_iff haz.ne', h1]; ring
  · intro hlt
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h | h
    · have := hVanti _ _ hz.le h hCmem.2.le
      rw [hCeq] at this; exact absurd this (not_lt.mpr hlt.le)
    · rw [h, hCeq] at hlt; exact lt_irrefl 1 hlt
  · intro hgt
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h | h
    · have := hVanti _ _ hCmem.1.le h (by linarith)
      rw [hCeq] at this; exact absurd this (not_lt.mpr hgt.le)
    · rw [← h, hCeq] at hgt; exact lt_irrefl 1 hgt

/-! ### Section 4: Infectious period properties -/

lemma rpow_pow_aux {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : a ≠ 0) (b : ℕ) :
    (x ^ ((b : ℝ) / a)) ^ a = x ^ b := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ ha', Real.rpow_natCast]

lemma laplace_integrable (T : InfectiousPeriod) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun t : ℝ => Real.exp (-(θ * t))) T.law := by
  have := T.isProb
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [T.nonneg] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

lemma laplace_zero (T : InfectiousPeriod) : laplace T 0 = 1 := by
  have := T.isProb; simp [laplace]

lemma laplace_pos (T : InfectiousPeriod) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < laplace T θ := by
  have := T.isProb
  have h := integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (Real.exp_pos _).le)
    (laplace_integrable T hθ)
  rw [laplace, h]
  have : Function.support (fun t : ℝ => Real.exp (-(θ * t))) = Set.univ := by
    ext t; simp [(Real.exp_pos _).ne']
  rw [this, measure_univ]; exact one_pos

lemma laplace_anti (T : InfectiousPeriod) {θ η : ℝ} (hθ : 0 ≤ θ) (h : θ ≤ η) :
    laplace T η ≤ laplace T θ := by
  refine integral_mono_ae (laplace_integrable T (hθ.trans h)) (laplace_integrable T hθ) ?_
  filter_upwards [T.nonneg] with t ht
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma law_pos_measure (T : InfectiousPeriod) : 0 < T.law {t : ℝ | 0 < t} := by
  have := T.isProb
  by_contra hcon
  have hzero : T.law {t : ℝ | 0 < t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hcon)
  have hae : (fun t : ℝ => t) =ᵐ[T.law] fun _ => 0 := by
    have h1 : ∀ᵐ t ∂T.law, ¬ (0 < t) := by
      rw [ae_iff]
      convert hzero using 2
      ext t; simp
    filter_upwards [T.nonneg, h1] with t ht hnt; linarith
  have := integral_congr_ae hae
  simp only [integral_zero] at this
  exact T.mean_pos.ne' this

lemma laplace_lt_one (T : InfectiousPeriod) {θ : ℝ} (hθ : 0 < θ) : laplace T θ < 1 := by
  have := T.isProb
  have hpos := law_pos_measure T
  have hdiff_int : Integrable (fun t : ℝ => 1 - Real.exp (-(θ * t))) T.law :=
    (integrable_const 1).sub (laplace_integrable T hθ.le)
  have hdiff_nn : 0 ≤ᵐ[T.law] fun t : ℝ => 1 - Real.exp (-(θ * t)) := by
    filter_upwards [T.nonneg] with t ht
    have h1 := Real.exp_le_one_iff.mpr (show -(θ * t) ≤ 0 by nlinarith)
    change 0 ≤ 1 - Real.exp (-(θ * t)); linarith
  have hdiff_pos : 0 < ∫ t, (1 - Real.exp (-(θ * t))) ∂T.law := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    refine lt_of_lt_of_le hpos (measure_mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Function.mem_support, ne_eq]
    have := Real.exp_lt_one_iff.mpr (show -(θ * t) < 0 by nlinarith)
    linarith
  rw [integral_sub (integrable_const 1) (laplace_integrable T hθ.le), integral_const] at hdiff_pos
  simp only [probReal_univ, one_smul] at hdiff_pos
  change laplace T θ < 1
  unfold laplace; linarith

lemma laplace_strictAnti (T : InfectiousPeriod) {θ η : ℝ} (hθ : 0 ≤ θ) (h : θ < η) :
    laplace T η < laplace T θ := by
  have := T.isProb
  have hdiff_int : Integrable (fun t : ℝ => Real.exp (-(θ * t)) - Real.exp (-(η * t))) T.law :=
    (laplace_integrable T hθ).sub (laplace_integrable T (hθ.trans h.le))
  have hdiff_nn : 0 ≤ᵐ[T.law] fun t : ℝ => Real.exp (-(θ * t)) - Real.exp (-(η * t)) := by
    filter_upwards [T.nonneg] with t ht
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hdiff_pos : 0 < ∫ t, (Real.exp (-(θ * t)) - Real.exp (-(η * t))) ∂T.law := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
    refine lt_of_lt_of_le (law_pos_measure T) (measure_mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Function.mem_support, ne_eq]
    have := Real.exp_lt_exp.mpr (show -(η * t) < -(θ * t) by nlinarith)
    linarith
  rw [integral_sub (laplace_integrable T hθ) (laplace_integrable T (hθ.trans h.le))] at hdiff_pos
  rw [laplace, laplace]; linarith

lemma laplace_lyapunov (T : InfectiousPeriod) {lamL : ℝ} (hl : 0 < lamL) {a b : ℕ} (ha : a ≠ 0)
    (hab : a ≤ b) :
    laplace T ((a : ℝ) * lamL) ^ b ≤ laplace T ((b : ℝ) * lamL) ^ a := by
  have := T.isProb
  have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  set p : ℝ := (b : ℝ) / a
  have hp : 1 ≤ p := (one_le_div ha').mpr (by exact_mod_cast hab)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
    convexOn_rpow hp
  have hfi : Integrable (fun t : ℝ => Real.exp (-((a : ℝ) * lamL * t))) T.law :=
    laplace_integrable T (by positivity)
  have hg : Integrable (fun t : ℝ => (Real.exp (-((a : ℝ) * lamL * t))) ^ p) T.law := by
    have heq : (fun t : ℝ => (Real.exp (-((a : ℝ) * lamL * t))) ^ p) =
        fun t : ℝ => Real.exp (-((b : ℝ) * lamL * t)) := by
      ext t; rw [← Real.exp_mul]; congr 1; simp only [p]; field_simp
    rw [heq]; exact laplace_integrable T (by positivity)
  have hJ := ConvexOn.map_integral_le hconv
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (Eventually.of_forall fun t => (Real.exp_pos _).le) hfi hg
  have heq : (∫ t, (Real.exp (-((a : ℝ) * lamL * t))) ^ p ∂T.law) = laplace T ((b : ℝ) * lamL) := by
    rw [laplace]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change (Real.exp (-((a : ℝ) * lamL * t))) ^ p = Real.exp (-((b : ℝ) * lamL * t))
    rw [← Real.exp_mul]; congr 1; simp only [p]; field_simp
  rw [heq] at hJ
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (laplace_pos T (by positivity)).le _) hJ a
  calc laplace T ((a : ℝ) * lamL) ^ b
      = (laplace T ((a : ℝ) * lamL) ^ p) ^ a := (rpow_pow_aux (laplace_pos T (by positivity)).le ha b).symm
    _ ≤ laplace T ((b : ℝ) * lamL) ^ a := hpow

/-- Successive drops of `q_k = laplace T (k * lamL)` strictly decrease for `k ≥ 0` (`q_0 = 1`). -/
lemma laplace_drops_strict (T : InfectiousPeriod) {lamL : ℝ} (hl : 0 < lamL) (k : ℕ) :
    laplace T (((k + 1 : ℕ) : ℝ) * lamL) - laplace T (((k + 2 : ℕ) : ℝ) * lamL) <
      laplace T ((k : ℝ) * lamL) - laplace T (((k + 1 : ℕ) : ℝ) * lamL) := by
  have := T.isProb
  have hI0 := laplace_integrable T (θ := (k : ℝ) * lamL) (by positivity)
  have hI1 := laplace_integrable T (θ := ((k + 1 : ℕ) : ℝ) * lamL) (by positivity)
  have hI2 := laplace_integrable T (θ := ((k + 2 : ℕ) : ℝ) * lamL) (by positivity)
  have hnn : 0 ≤ᵐ[T.law] fun t : ℝ =>
      (Real.exp (-((k : ℝ) * lamL * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t))) -
      (Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t)) - Real.exp (-(((k + 2 : ℕ) : ℝ) * lamL * t))) := by
    filter_upwards [T.nonneg] with t ht
    have hfac : (Real.exp (-((k : ℝ) * lamL * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t))) -
        (Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t)) - Real.exp (-(((k + 2 : ℕ) : ℝ) * lamL * t))) =
        Real.exp (-((k : ℝ) * lamL * t)) * (1 - Real.exp (-(lamL * t))) ^ 2 := by
      have e1 : -(((k + 1 : ℕ) : ℝ) * lamL * t) = -((k : ℝ) * lamL * t) + -(lamL * t) := by push_cast; ring
      have e2 : -(((k + 2 : ℕ) : ℝ) * lamL * t) = -((k : ℝ) * lamL * t) + (-(lamL * t) + -(lamL * t)) := by push_cast; ring
      rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [hfac]; positivity
  have hpos : 0 < ∫ t, ((Real.exp (-((k : ℝ) * lamL * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t))) -
      (Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t)) - Real.exp (-(((k + 2 : ℕ) : ℝ) * lamL * t)))) ∂T.law := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn ((hI0.sub hI1).sub (hI1.sub hI2))]
    refine lt_of_lt_of_le (law_pos_measure T) (measure_mono fun t ht => ?_)
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Function.mem_support, ne_eq]
    have hfac : (Real.exp (-((k : ℝ) * lamL * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t))) -
        (Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t)) - Real.exp (-(((k + 2 : ℕ) : ℝ) * lamL * t))) =
        Real.exp (-((k : ℝ) * lamL * t)) * (1 - Real.exp (-(lamL * t))) ^ 2 := by
      have e1 : -(((k + 1 : ℕ) : ℝ) * lamL * t) = -((k : ℝ) * lamL * t) + -(lamL * t) := by push_cast; ring
      have e2 : -(((k + 2 : ℕ) : ℝ) * lamL * t) = -((k : ℝ) * lamL * t) + (-(lamL * t) + -(lamL * t)) := by push_cast; ring
      rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [hfac]
    have hlt : Real.exp (-(lamL * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact (mul_pos (Real.exp_pos _) (sq_pos_of_pos (by linarith))).ne'
  have hI01 : Integrable (fun t : ℝ => Real.exp (-((k : ℝ) * lamL * t)) - Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t))) T.law :=
    hI0.sub hI1
  have hI12 : Integrable (fun t : ℝ => Real.exp (-(((k + 1 : ℕ) : ℝ) * lamL * t)) - Real.exp (-(((k + 2 : ℕ) : ℝ) * lamL * t))) T.law :=
    hI1.sub hI2
  rw [integral_sub hI01 hI12, integral_sub hI0 hI1, integral_sub hI1 hI2] at hpos
  change laplace T (((k + 1 : ℕ) : ℝ) * lamL) - laplace T (((k + 2 : ℕ) : ℝ) * lamL) <
    laplace T ((k : ℝ) * lamL) - laplace T (((k + 1 : ℕ) : ℝ) * lamL)
  unfold laplace; linarith

lemma avgDrop_strictAnti {q : ℕ → ℝ} (first : q 0 - q 1 < 1 - q 0)
    (drops : ∀ i, q (i + 1) - q (i + 2) < q i - q (i + 1)) :
    StrictAnti (fun i => (1 - q i) / ((i : ℝ) + 1)) := by
  have bound : ∀ i : ℕ, ((i : ℝ) + 1) * (q i - q (i + 1)) < 1 - q i := by
    intro i; induction i with
    | zero => simpa using first
    | succ i ih =>
      push_cast
      have h := mul_lt_mul_of_pos_left (drops i) (show 0 < (i : ℝ) + 1 + 1 by positivity)
      linarith
  apply strictAnti_nat_of_succ_lt
  intro i
  simp only [Nat.cast_add, Nat.cast_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [bound i]

/-- Thinned infectious period `(1 - a) δ_0 + a T` for `a ∈ (0, 1]`. -/
noncomputable def thinnedLaw (T : InfectiousPeriod) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    InfectiousPeriod where
  law := ENNReal.ofReal (1 - a) • Measure.dirac 0 + ENNReal.ofReal a • T.law
  isProb := by
    have := T.isProb
    constructor
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ha.le, sub_add_cancel, ENNReal.ofReal_one]
  nonneg := by
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · rw [ae_iff, Measure.smul_apply, smul_eq_mul]
      simp
    · rw [ae_iff, Measure.smul_apply, smul_eq_mul]
      simp only [mul_eq_zero, ENNReal.ofReal_eq_zero]
      exact Or.inr (by simpa only [not_le] using ae_iff.mp T.nonneg)
  integrable_id := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (f := fun t : ℝ => t) (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact T.integrable_id.smul_measure ENNReal.ofReal_ne_top
  mean_pos := by
    have hi1 : Integrable (fun t : ℝ => t) (ENNReal.ofReal (1 - a) • Measure.dirac 0) :=
      (integrable_dirac (f := fun t : ℝ => t) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun t : ℝ => t) (ENNReal.ofReal a • T.law) :=
      T.integrable_id.smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure, integral_dirac]
    simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - a), ENNReal.toReal_ofReal ha.le,
      smul_eq_mul, mul_zero, zero_add]
    exact mul_pos ha T.mean_pos

lemma thinnedLaw_laplace (T : InfectiousPeriod) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    laplace (thinnedLaw T a ha ha1) θ = 1 - a + a * laplace T θ := by
  have hi1 : Integrable (fun t : ℝ => Real.exp (-(θ * t))) (ENNReal.ofReal (1 - a) • Measure.dirac 0) :=
    (integrable_dirac (f := fun t : ℝ => Real.exp (-(θ * t))) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable (fun t : ℝ => Real.exp (-(θ * t))) (ENNReal.ofReal a • T.law) :=
    (laplace_integrable T hθ).smul_measure ENNReal.ofReal_ne_top
  rw [laplace, thinnedLaw]
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - a), ENNReal.toReal_ofReal ha.le,
    smul_eq_mul, mul_zero, neg_zero, Real.exp_zero, mul_one, laplace]

/-! ### Section 5: General single-crossing engine & classical mixed-size families -/

/-- Infinite-support single-crossing lemma (from PR #1245's `HouseholdRatio.crossing`,
generalized slightly to support arbitrary `ℕ`-indexed positive weights). -/
theorem tsum_cross_lt {D U A : ℕ → ℝ} {L : ℝ}
    (dp : ∀ i, 0 < D i) (up : ∀ i, 0 < U i)
    (sd : Summable D) (su : Summable U)
    (wd : Summable (fun i : ℕ => ((i : ℝ) + 1) * D i))
    (wu : Summable (fun i : ℕ => ((i : ℝ) + 1) * U i))
    (mass : ∑' i : ℕ, D i = ∑' i : ℕ, U i)
    (inc : StrictMono A)
    (ratio : ∀ i : ℕ, Real.log (U i) - Real.log (D i) = ((i : ℝ) + 1) * (A i - L)) :
    ∑' i : ℕ, ((i : ℝ) + 1) * D i < ∑' i : ℕ, ((i : ℝ) + 1) * U i := by
  have large (i : ℕ) (h : L < A i) : D i < U i := by
    by_contra! bad
    have pos : 0 < ((i : ℝ) + 1) * (A i - L) := mul_pos (by positivity) (by linarith)
    linarith [ratio i, Real.log_le_log (up i) bad]
  have small (i : ℕ) (h : A i < L) : U i < D i := by
    by_contra! bad
    have neg : ((i : ℝ) + 1) * (A i - L) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith [ratio i, Real.log_le_log (dp i) bad]
  have ex : ∃ i, L ≤ A i := by
    by_contra! h
    have := su.tsum_lt_tsum (g := D) (fun i => (small i (h i)).le) (small 0 (h 0)) sd
    exact this.ne mass.symm
  classical
  let n := Nat.find ex
  have tailLt (i : ℕ) (h : n < i) : D i < U i :=
    large i ((Nat.find_spec ex).trans_lt (inc h))
  let K := (n : ℝ) + 1
  have shift {f : ℕ → ℝ} (s : Summable f) (w : Summable (fun i : ℕ => ((i : ℝ) + 1) * f i)) :
      Summable (fun i : ℕ => ((i : ℝ) + 1) * f i - K * f i) := w.sub (s.mul_left K)
  have diff (i : ℕ) :
      (((i : ℝ) + 1) * U i - K * U i) - (((i : ℝ) + 1) * D i - K * D i) =
      ((i : ℝ) - n) * (U i - D i) := by dsimp [K]; ring
  have order (i : ℕ) : ((i : ℝ) + 1) * D i - K * D i ≤ ((i : ℝ) + 1) * U i - K * U i := by
    rw [← sub_nonneg, diff]
    rcases lt_trichotomy i n with h | h | h
    · have s := small i (lt_of_not_ge (Nat.find_min ex h))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))
        (sub_nonpos.mpr s.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))
        (sub_nonneg.mpr (tailLt i h).le)
  have strict : ((n + 1 : ℕ) : ℝ) * D (n + 1) + D (n + 1) - K * D (n + 1) <
      ((n + 1 : ℕ) : ℝ) * U (n + 1) + U (n + 1) - K * U (n + 1) := by
    have := diff (n + 1)
    have hpos : 0 < (((n + 1 : ℕ) : ℝ) - n) * (U (n + 1) - D (n + 1)) :=
      mul_pos (sub_pos.mpr (by exact_mod_cast Nat.lt_succ_self n))
        (sub_pos.mpr (tailLt _ (Nat.lt_succ_self n)))
    linarith
  have strict' : (((n + 1 : ℕ) : ℝ) + 1) * D (n + 1) - K * D (n + 1) <
      (((n + 1 : ℕ) : ℝ) + 1) * U (n + 1) - K * U (n + 1) := by linarith
  have h := (shift sd wd).tsum_lt_tsum order strict' (shift su wu)
  rw [wd.tsum_sub (sd.mul_left K), wu.tsum_sub (su.mul_left K),
    sd.tsum_mul_left, su.tsum_mul_left, mass] at h
  exact (sub_lt_sub_iff_right _).mp h

/-! #### Family 1: Binomial housemates `M ~ Binomial(m, a)` (`m ≥ 1`, `0 < a ≤ 1`) -/

noncomputable def V (L p t : ℝ) : ℝ := Real.log (Real.exp (L * t) - p) - Real.log (1 - p)

lemma exp_sub_pos {L p t : ℝ} (hp : p < 1) (hL : 0 < L) (ht : 0 ≤ t) :
    0 < Real.exp (L * t) - p := by
  have := Real.add_one_le_exp (L * t)
  have h : 0 ≤ L * t := mul_nonneg hL.le ht
  linarith

lemma exp_hasDeriv (L t : ℝ) : HasDerivAt (fun t => Real.exp (L * t)) (L * Real.exp (L * t)) t :=
  (((hasDerivAt_id t).const_mul L).exp).congr_deriv (by simp [mul_comm])

lemma V_hasDeriv {L p t : ℝ} (hp : p < 1) (hL : 0 < L) (ht : 0 ≤ t) :
    HasDerivAt (V L p) (L * Real.exp (L * t) / (Real.exp (L * t) - p)) t :=
  (((exp_hasDeriv L t).sub_const p).log (exp_sub_pos hp hL ht).ne').sub_const _

lemma V_aux {L p : ℝ} (hp0 : 0 < p) (hp : p < 1) (hL : 0 < L) (hpL : p * L ≤ 1 - p) {t : ℝ}
    (ht : 0 < t) : V L p t < t * (1 + t) * (L * Real.exp (L * t) / (Real.exp (L * t) - p)) := by
  let f : ℝ → ℝ := fun t =>
    t * (1 + t) * (L * Real.exp (L * t) / (Real.exp (L * t) - p)) - V L p t
  have hd : ∀ s, 0 ≤ s → HasDerivAt f (s * L * Real.exp (L * s) *
      (2 * (Real.exp (L * s) - p) - p * L * (1 + s)) / (Real.exp (L * s) - p) ^ 2) s := by
    intro s hs
    have hE := exp_sub_pos hp hL hs
    have h1 : HasDerivAt (fun t : ℝ => t * (1 + t)) (1 * (1 + s) + s * 1) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_id s).const_add 1)
    have h2 : HasDerivAt (fun t => L * Real.exp (L * t) / (Real.exp (L * t) - p))
        ((L * (L * Real.exp (L * s)) * (Real.exp (L * s) - p) -
          L * Real.exp (L * s) * (L * Real.exp (L * s))) / (Real.exp (L * s) - p) ^ 2) s :=
      ((exp_hasDeriv L s).const_mul L).div ((exp_hasDeriv L s).sub_const p) hE.ne'
    refine ((h1.mul h2).sub (V_hasDeriv hp hL hs)).congr_deriv ?_
    have hE' := hE.ne'; field_simp; ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hd s hs.le).deriv]
    have hE := exp_sub_pos hp hL hs.le
    have h1 := Real.add_one_le_exp (L * s)
    have h2 : 0 < (2 - p) * (L * s) := mul_pos (by linarith) (mul_pos hL hs)
    have h3 : 0 < 2 * (Real.exp (L * s) - p) - p * L * (1 + s) := by nlinarith
    positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  have h0 : f 0 = 0 := by simp [f, V]
  rw [h0] at h; simp only [f] at h; linarith

lemma V_ratio_mono {L p : ℝ} (hp0 : 0 < p) (hp : p < 1) (hL : 0 < L) (hpL : p * L ≤ 1 - p) :
    StrictMonoOn (fun t => (1 + t⁻¹) * V L p t) (Set.Ioi 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => (1 + t⁻¹) * V L p t)
      ((t * (1 + t) * (L * Real.exp (L * t) / (Real.exp (L * t) - p)) - V L p t) / t ^ 2) t := by
    intro t ht
    have hE := (exp_sub_pos hp hL ht.le).ne'
    refine (((hasDerivAt_inv ht.ne').const_add 1).mul (V_hasDeriv hp hL ht.le)).congr_deriv ?_
    have ht' := ht.ne'; field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioi, Set.mem_Ioi] at ht
  rw [(hd t ht).deriv]
  exact div_pos (sub_pos.mpr (V_aux hp0 hp hL hpL ht)) (by positivity)

lemma brace_rewrite {p π q : ℝ} (hp0 : 0 < p) (hπ : 0 < π) {k m : ℕ} (hm : 0 < m) :
    π ^ k * q ^ m = p ^ k * (Real.exp (Real.log (π / p) * ((k : ℝ) / m)) * q) ^ m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h : Real.exp (Real.log (π / p) * ((k : ℝ) / m)) ^ m = (π / p) ^ k := by
    rw [← Real.exp_nat_mul]
    have : (m : ℝ) * (Real.log (π / p) * ((k : ℝ) / m)) = (k : ℝ) * Real.log (π / p) := by field_simp
    rw [this, Real.exp_nat_mul, Real.exp_log (div_pos hπ hp0)]
  rw [mul_pow, h, div_pow]; field_simp

lemma neg_log_le_V {p π q : ℝ} (hp0 : 0 < p) (hp : p < 1) (hpπ : p < π) (hq : 0 < q) {k m : ℕ}
    (hm : 0 < m) (h : p ^ k * (1 - p + p * q) ^ m ≤ π ^ k * q ^ m) :
    -Real.log q ≤ V (Real.log (π / p)) p ((k : ℝ) / m) := by
  have hπ := hp0.trans hpπ
  have hL : 0 < Real.log (π / p) := Real.log_pos ((one_lt_div hp0).mpr hpπ)
  have hE := exp_sub_pos hp hL (show (0 : ℝ) ≤ (k : ℝ) / m by positivity)
  rw [brace_rewrite hp0 hπ hm] at h
  have h1 := le_of_mul_le_mul_left h (pow_pos hp0 k)
  have h2 := le_of_pow_le_pow_left₀ hm.ne' (by positivity) h1
  have h3 : 1 - p ≤ (Real.exp (Real.log (π / p) * ((k : ℝ) / m)) - p) * q := by linarith
  have h4 := Real.log_le_log (by linarith) h3
  rw [Real.log_mul hE.ne' hq.ne'] at h4
  rw [V]; linarith

lemma brace_lt_of_lt_V {p π q : ℝ} (hp0 : 0 < p) (hp : p < 1) (hpπ : p < π) (hq : 0 < q) {k m : ℕ}
    (hm : 0 < m) (h : -Real.log q < V (Real.log (π / p)) p ((k : ℝ) / m)) :
    p ^ k * (1 - p + p * q) ^ m < π ^ k * q ^ m := by
  have hπ := hp0.trans hpπ
  have hL : 0 < Real.log (π / p) := Real.log_pos ((one_lt_div hp0).mpr hpπ)
  have hE := exp_sub_pos hp hL (show (0 : ℝ) ≤ (k : ℝ) / m by positivity)
  rw [brace_rewrite hp0 hπ hm]
  have h1 : Real.log (1 - p) < Real.log ((Real.exp (Real.log (π / p) * ((k : ℝ) / m)) - p) * q) := by
    rw [Real.log_mul hE.ne' hq.ne']; rw [V] at h; linarith
  have h2 := (Real.log_lt_log_iff (by linarith) (mul_pos hE hq)).mp h1
  have h3 : 1 - p + p * q < Real.exp (Real.log (π / p) * ((k : ℝ) / m)) * q := by linarith
  have h4 : 0 ≤ 1 - p + p * q := by have := mul_pos hp0 hq; linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h3 h4 hm.ne') (pow_pos hp0 k)

lemma cross_step {s : ℕ → ℝ} {p π : ℝ} {N : ℕ} (hs : ∀ j, 0 < s j)
    (hq : ∀ i j, i ≤ j → s i ^ (j + 1) ≤ s j ^ (i + 1))
    (hp0 : 0 < p) (hpπ : p < π) (hπ1 : π < 1) {i j : ℕ} (hij : i < j) (hj : j ≤ N)
    (h : p ^ (i + 1) * (1 - p + p * s i) ^ (N - i) ≤ π ^ (i + 1) * s i ^ (N - i)) :
    p ^ (j + 1) * (1 - p + p * s j) ^ (N - j) < π ^ (j + 1) * s j ^ (N - j) := by
  have hp1 : p < 1 := hpπ.trans hπ1
  have hπ := hp0.trans hpπ
  rcases hj.eq_or_lt with rfl | hjN
  · simpa using pow_lt_pow_left₀ hpπ hp0.le (Nat.succ_ne_zero j)
  have hL : 0 < Real.log (π / p) := Real.log_pos ((one_lt_div hp0).mpr hpπ)
  have hpL : p * Real.log (π / p) ≤ 1 - p := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hπ hp0)
    have h2 : p * (π / p - 1) = π - p := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith
  have hiN : i < N := hij.trans hjN
  have hi' : (0 : ℝ) < ((N - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hiN
  have hj' : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjN
  have hci : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub hiN.le
  have hcj : ((N - j : ℕ) : ℝ) = N - j := Nat.cast_sub hjN.le
  have hijR : (i : ℝ) < j := by exact_mod_cast hij
  have h1 := neg_log_le_V hp0 hp1 hpπ (hs i) (Nat.sub_pos_of_lt hiN) h
  refine brace_lt_of_lt_V hp0 hp1 hpπ (hs j) (Nat.sub_pos_of_lt hjN) ?_
  set ti : ℝ := ((i + 1 : ℕ) : ℝ) / ((N - i : ℕ) : ℝ) with hti
  set tj : ℝ := ((j + 1 : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) with htj
  have hti0 : 0 < ti := div_pos (by positivity) hi'
  have htj0 : 0 < tj := div_pos (by positivity) hj'
  have htt : ti < tj := by
    rw [hti, htj, div_lt_div_iff₀ hi' hj', hci, hcj]; push_cast
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h2 := V_ratio_mono hp0 hp1 hL hpL hti0 htj0 htt
  have ei : 1 + ti⁻¹ = ((N : ℝ) + 1) / ((i : ℝ) + 1) := by
    rw [hti, hci]; push_cast
    have : (N : ℝ) - i ≠ 0 := by rw [← hci]; exact hi'.ne'
    field_simp; ring
  have ej : 1 + tj⁻¹ = ((N : ℝ) + 1) / ((j : ℝ) + 1) := by
    rw [htj, hcj]; push_cast
    have : (N : ℝ) - j ≠ 0 := by rw [← hcj]; exact hj'.ne'
    field_simp; ring
  simp only [ei, ej] at h2
  have h3 := Real.log_le_log (pow_pos (hs i) _) (hq i j hij.le)
  rw [Real.log_pow, Real.log_pow] at h3; push_cast at h3
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hi1 hj1, mul_assoc, mul_assoc,
    mul_lt_mul_iff_right₀ hN1] at h2
  have h4 := mul_le_mul_of_nonneg_right h1 hj1.le
  have h5 : -Real.log (s j) * ((i : ℝ) + 1) < V (Real.log (π / p)) p tj * ((i : ℝ) + 1) := by linarith
  exact lt_of_mul_lt_mul_right h5 hi1.le

lemma sum_cross {d : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (h0 : ∑ j ∈ range (N + 1), d j = 0)
    (hstep : ∀ i j, i < j → j ≤ N → 0 ≤ d i → 0 < d j) (hlast : 0 < d N) :
    0 < ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * d j := by
  classical
  have hex : ∃ i, i ≤ N ∧ 0 ≤ d i := ⟨N, le_rfl, hlast.le⟩
  obtain ⟨m, ⟨hmN, hm0⟩, hmin⟩ : ∃ m, (m ≤ N ∧ 0 ≤ d m) ∧ ∀ i < m, d i < 0 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
    by_contra hcon
    exact Nat.find_min hex hi ⟨hi.le.trans (Nat.find_spec hex).1, not_lt.mp hcon⟩
  have hsum : ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * d j =
      ∑ j ∈ range (N + 1), ((j : ℝ) - m) * d j := by
    have : ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * d j - ∑ j ∈ range (N + 1), ((j : ℝ) - m) * d j =
        ((m : ℝ) + 1) * ∑ j ∈ range (N + 1), d j := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h0, mul_zero] at this; linarith
  rw [hsum]
  refine sum_pos' (fun j hj => ?_) ?_
  · rcases lt_trichotomy j m with h | h | h
    · have h1 := hmin j h
      have h2 : (j : ℝ) < m := by exact_mod_cast h
      exact (mul_pos_of_neg_of_neg (by linarith) h1).le
    · rw [h]; simp
    · have h1 := hstep m j h (by have := mem_range.mp hj; omega) hm0
      have h2 : (m : ℝ) < j := by exact_mod_cast h
      exact (mul_pos (by linarith) h1).le
  · rcases hmN.eq_or_lt with h | h
    · refine ⟨0, mem_range.mpr (by omega), ?_⟩
      have h1 := hmin 0 (by omega)
      have h2 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      push_cast; exact mul_pos_of_neg_of_neg (by linarith) h1
    · refine ⟨N, mem_range.mpr (by omega), ?_⟩
      have h2 : (m : ℝ) < N := by exact_mod_cast h
      exact mul_pos (by linarith) hlast

/-- Binomial housemate distribution `M ~ Binomial(m, a)` (`m ≥ 1`, `0 < a ≤ 1`). -/
noncomputable def binomialLaw (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    HousemateLaw where
  pmf k := if k ≤ m then (m.choose k : ℝ) * a ^ k * (1 - a) ^ (m - k) else 0
  nonneg k := by
    split_ifs
    · have : 0 ≤ 1 - a := by linarith
      positivity
    · exact le_rfl
  summable_pmf := summable_of_ne_finset_zero (s := range (m + 1)) fun k hk => by
    rw [mem_range, not_lt] at hk; simp [show ¬ k ≤ m by omega]
  sum_one := by
    rw [tsum_eq_sum (s := range (m + 1)) (fun k hk => by
      rw [mem_range, not_lt] at hk; simp [show ¬ k ≤ m by omega])]
    calc ∑ k ∈ range (m + 1), (if k ≤ m then (m.choose k : ℝ) * a ^ k * (1 - a) ^ (m - k) else 0)
        = ∑ k ∈ range (m + 1), a ^ k * (1 - a) ^ (m - k) * (m.choose k : ℝ) :=
          sum_congr rfl fun k hk => by
            have := Nat.le_of_lt_succ (mem_range.mp hk); simp [this]; ring
      _ = (a + (1 - a)) ^ m := (add_pow a (1 - a) m).symm
      _ = 1 := by ring
  summable_mean := summable_of_ne_finset_zero (s := range (m + 1)) fun k hk => by
    rw [mem_range, not_lt] at hk; simp [show ¬ k ≤ m by omega]
  has_pos := ⟨m, hm, by simp [pow_pos ha m]⟩

lemma binomial_pgfDeriv (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (k : ℕ) (x : ℝ) :
    pgfDeriv (binomialLaw m hm a ha ha1) k x =
      if k ≤ m then (m.choose k : ℝ) * a ^ k * (1 - a + a * x) ^ (m - k) else 0 := by
  unfold pgfDeriv binomialLaw
  split_ifs with hkm
  · rw [tsum_eq_sum (s := range (m - k + 1)) (fun j hj => by
      rw [mem_range, not_lt] at hj; simp [show ¬ j + k ≤ m by omega])]
    rw [add_comm (1 - a) (a * x), add_pow, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m - k := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjk : j + k ≤ m := by omega
    simp only [if_pos hjk]
    have hchoose : (m.choose (j + k) : ℝ) * ((j + k).choose k : ℝ) =
        (m.choose k : ℝ) * ((m - k).choose j : ℝ) := by
      have h1 := Nat.choose_mul (n := m) (k := j + k) (s := k) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hsub : m - (j + k) = m - k - j := by omega
    rw [hsub, pow_add a j k, mul_pow]
    calc (m.choose (j + k) : ℝ) * (a ^ j * a ^ k) * (1 - a) ^ (m - k - j) *
            ((j + k).choose k : ℝ) * x ^ j
        = ((m.choose (j + k) : ℝ) * ((j + k).choose k : ℝ)) *
            (a ^ k * (a ^ j * x ^ j * (1 - a) ^ (m - k - j))) := by ring
      _ = _ := by rw [hchoose]; ring
  · refine (tsum_congr fun j => ?_).trans tsum_zero
    have : ¬ j + k ≤ m := by omega
    simp [this]

/-- **Theorem (Binomial housemates, unconditional)**: for every `m ≥ 1`, `a ∈ (0, 1]`,
every infectious period `T`, and all `lamL, lamG > 0` with `R_* > 1`, `hC < h̃_D`. -/
theorem binomial_hd_gt_hc (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (T : InfectiousPeriod) {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    (hR : 1 < mixedRstar (binomialLaw m hm a ha ha1) (laplace T) (mean T) lamL lamG) :
    MixedHerdGt (binomialLaw m hm a ha ha1) (laplace T) (mean T) lamL lamG := by
  set M := binomialLaw m hm a ha ha1
  set u := U (laplace T) lamL
  have h0 : laplace T 0 = 1 := laplace_zero T
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (by positivity)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T (show 0 < lamL by exact hl)
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hgm : 0 < lamG * mean T := mul_pos hg T.mean_pos
  obtain ⟨hC, κHat, πHat, hChyp, hKhyp, hp0, hpπ, hzmem, hgt, _⟩ :=
    mixed_exists_unique M h0 hu hu1 hanti hgm hR
  refine ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem, hgt ?_⟩
  set p := mixedSurv M (laplace T) lamL πHat
  have hπ1 : πHat < 1 := hKhyp.2.1.2
  have hp1 : p < 1 := hpπ.trans hπ1
  have hDid := mixed_D_identities M (mT := mean T) (lamG := lamG) h0 hu hu1 hanti hKhyp.2.1.1.le hπ1.le
  have hUid := mixed_U_identities M (mT := mean T) (lamG := lamG) hu hu1 hanti hp0.le hp1.le
  set s : ℕ → ℝ := fun j => 1 - a + a * u j
  have hs_pos : ∀ j, 0 < s j := fun j => add_pos_of_nonneg_of_pos (by linarith) (mul_pos ha (hu j))
  have hs_lyap : ∀ i j, i ≤ j → s i ^ (j + 1) ≤ s j ^ (i + 1) := by
    intro i j hij
    have e : ∀ k, s k = laplace (thinnedLaw T a ha ha1) (((k + 1 : ℕ) : ℝ) * lamL) := fun k =>
      (thinnedLaw_laplace T ha ha1 (by positivity)).symm
    rw [e i, e j]
    exact laplace_lyapunov (thinnedLaw T a ha ha1) hl (Nat.succ_ne_zero i) (Nat.add_le_add_right hij 1)
  have hd_eq : ∀ j ≤ m, mixedD M u πHat j - mixedU M u p j =
      (G u j 1 * (m.choose j : ℝ) * a ^ j) *
        (πHat ^ (j + 1) * s j ^ (m - j) - p ^ (j + 1) * (1 - p + p * s j) ^ (m - j)) := by
    intro j hj
    dsimp only [mixedD, mixedU, M]
    rw [binomial_pgfDeriv m hm ha ha1, binomial_pgfDeriv m hm ha ha1, if_pos hj, if_pos hj]
    have e : 1 - a + a * (1 - p + p * u j) = 1 - p + p * s j := by dsimp [s]; ring
    rw [e]; ring
  have hc : ∀ j ≤ m, 0 < G u j 1 * (m.choose j : ℝ) * a ^ j := fun j hj =>
    mul_pos (mul_pos (G_pos j u hanti 1 hu1) (by exact_mod_cast Nat.choose_pos hj)) (pow_pos ha j)
  have hmass : ∑ j ∈ range (m + 1), (mixedD M u πHat j - mixedU M u p j) = 0 := by
    have h1 : ∑' j : ℕ, mixedD M u πHat j = ∑ j ∈ range (m + 1), mixedD M u πHat j :=
      tsum_eq_sum fun j hj => by
        rw [mem_range, not_lt] at hj
        dsimp only [mixedD, M]; rw [binomial_pgfDeriv m hm ha ha1, if_neg (by omega)]; ring
    have h2 : ∑' j : ℕ, mixedU M u p j = ∑ j ∈ range (m + 1), mixedU M u p j :=
      tsum_eq_sum fun j hj => by
        rw [mem_range, not_lt] at hj
        dsimp only [mixedU, M]; rw [binomial_pgfDeriv m hm ha ha1, if_neg (by omega)]; ring
    rw [sum_sub_distrib, ← h1, ← h2, ← hDid.2.1, hUid.2.1, sub_self]
  have hcross := sum_cross (d := fun j => mixedD M u πHat j - mixedU M u p j) hm hmass
    (fun i j hij hj hi => by
      rw [hd_eq i (by omega)] at hi
      rw [hd_eq j hj]
      exact mul_pos (hc j hj) (sub_pos.mpr (cross_step hs_pos hs_lyap hp0 hpπ hπ1 hij hj
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right hi (hc i (by omega)))))))
    (by
      rw [hd_eq m le_rfl]
      refine mul_pos (hc m le_rfl) (sub_pos.mpr ?_)
      simpa using pow_lt_pow_left₀ hpπ hp0.le (Nat.succ_ne_zero m))
  have hmomD : ∑' j : ℕ, ((j : ℝ) + 1) * mixedD M u πHat j =
      ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * mixedD M u πHat j :=
    tsum_eq_sum fun j hj => by
      rw [mem_range, not_lt] at hj
      dsimp only [mixedD, M]; rw [binomial_pgfDeriv m hm ha ha1, if_neg (by omega)]; ring
  have hmomU : ∑' j : ℕ, ((j : ℝ) + 1) * mixedU M u p j =
      ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * mixedU M u p j :=
    tsum_eq_sum fun j hj => by
      rw [mem_range, not_lt] at hj
      dsimp only [mixedU, M]; rw [binomial_pgfDeriv m hm ha ha1, if_neg (by omega)]; ring
  have hsub : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * (mixedD M u πHat j - mixedU M u p j) =
      (∑' j : ℕ, ((j : ℝ) + 1) * mixedD M u πHat j) - ∑' j : ℕ, ((j : ℝ) + 1) * mixedU M u p j := by
    rw [hmomD, hmomU, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [hsub] at hcross
  calc mixedRU M (laplace T) (mean T) lamL lamG (1 - p)
      = lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedU M u p j := hUid.2.2.2
    _ < lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedD M u πHat j :=
        mul_lt_mul_of_pos_left (by linarith) hgm
    _ = mixedRDI M (laplace T) (mean T) lamL lamG πHat := hDid.2.2.2.symm
    _ = 1 := hKhyp.2.2.2.2.1

/-- **Corollary (Conjecture 4.12 for all `n ≥ 2`)**: common household size `n ≥ 2`
is the special case `m = n - 1`, `a = 1` of `binomial_hd_gt_hc`. -/
theorem common_size_hd_gt_hc (n : ℕ) (hn : 2 ≤ n) (T : InfectiousPeriod)
    {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    (hR : 1 < mixedRstar (binomialLaw (n - 1) (by omega) 1 one_pos le_rfl) (laplace T) (mean T) lamL lamG) :
    MixedHerdGt (binomialLaw (n - 1) (by omega) 1 one_pos le_rfl) (laplace T) (mean T) lamL lamG :=
  binomial_hd_gt_hc (n - 1) (by omega) one_pos le_rfl T hl hg hR

/-! #### Family 2: Poisson housemates `M ~ Poisson(b)` (`b > 0`) -/

noncomputable def poissonLaw (b : ℝ) (hb : 0 < b) : HousemateLaw where
  pmf m := Real.exp (-b) * (b ^ m / (m.factorial : ℝ))
  nonneg m := by positivity
  summable_pmf := (Real.summable_pow_div_factorial b).mul_left (Real.exp (-b))
  sum_one := by
    rw [tsum_mul_left,
      (show ∑' n : ℕ, b ^ n / (n.factorial : ℝ) = Real.exp b by
        rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp b).tsum_eq),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  summable_mean := by
    refine (summable_nat_add_iff 1).mp ?_
    have heq : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (Real.exp (-b) * (b ^ (m + 1) / ((m + 1).factorial : ℝ)))) =
        fun m : ℕ => Real.exp (-b) * b * (b ^ m / (m.factorial : ℝ)) := by
      ext m; rw [Nat.factorial_succ, pow_succ]; push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact (Real.summable_pow_div_factorial b).mul_left _
  has_pos := ⟨1, le_rfl, by positivity⟩

lemma poisson_pgfDeriv {b : ℝ} (hb : 0 < b) (k : ℕ) (x : ℝ) :
    pgfDeriv (poissonLaw b hb) k x =
      (b ^ k / (k.factorial : ℝ)) * Real.exp (b * (x - 1)) := by
  unfold pgfDeriv poissonLaw
  have hterm : ∀ j, Real.exp (-b) * (b ^ (j + k) / ((j + k).factorial : ℝ)) *
      ((j + k).choose k : ℝ) * x ^ j =
      Real.exp (-b) * (b ^ k / (k.factorial : ℝ)) * ((b * x) ^ j / (j.factorial : ℝ)) := by
    intro j
    have hc : ((j + k).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) = ((j + k).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
      simp only [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    have hjk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
    have hch : ((j + k).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left k j)).ne'
    rw [pow_add, mul_pow, ← hc]
    field_simp
  simp_rw [hterm]
  rw [tsum_mul_left,
    (show ∑' n : ℕ, (b * x) ^ n / (n.factorial : ℝ) = Real.exp (b * x) by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (b * x)).tsum_eq)]
  rw [mul_comm (Real.exp (-b)), mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Theorem (Poisson housemates, unconditional)**: for every `b > 0`, every
infectious period `T`, and all `lamL, lamG > 0` with `R_* > 1`, `hC < h̃_D`. -/
theorem poisson_hd_gt_hc {b : ℝ} (hb : 0 < b) (T : InfectiousPeriod)
    {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    (hR : 1 < mixedRstar (poissonLaw b hb) (laplace T) (mean T) lamL lamG) :
    MixedHerdGt (poissonLaw b hb) (laplace T) (mean T) lamL lamG := by
  set M := poissonLaw b hb
  set u := U (laplace T) lamL
  have h0 : laplace T 0 = 1 := laplace_zero T
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (by positivity)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T hl
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hgm : 0 < lamG * mean T := mul_pos hg T.mean_pos
  obtain ⟨hC, κHat, πHat, hChyp, hKhyp, hp0, hpπ, hzmem, hgt, _⟩ :=
    mixed_exists_unique M h0 hu hu1 hanti hgm hR
  refine ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem, hgt ?_⟩
  set p := mixedSurv M (laplace T) lamL πHat
  have hπ1 : πHat < 1 := hKhyp.2.1.2
  have hp1 : p < 1 := hpπ.trans hπ1
  have hDid := mixed_D_identities M (mT := mean T) (lamG := lamG) h0 hu hu1 hanti hKhyp.2.1.1.le hπ1.le
  have hUid := mixed_U_identities M (mT := mean T) (lamG := lamG) hu hu1 hanti hp0.le hp1.le
  have hDpos : ∀ k, 0 < mixedD M u πHat k := fun k => by
    rw [mixedD, poisson_pgfDeriv hb]
    have := G_pos k u hanti 1 hu1; have := hKhyp.2.1.1; positivity
  have hUpos : ∀ k, 0 < mixedU M u p k := fun k => by
    rw [mixedU, poisson_pgfDeriv hb]
    have := G_pos k u hanti 1 hu1; positivity
  have hfirst : u 0 - u 1 < 1 - u 0 := by
    simpa [u, U, h0] using laplace_drops_strict T hl 0
  have hdrops : ∀ i, u (i + 1) - u (i + 2) < u i - u (i + 1) := fun i => by
    have h := laplace_drops_strict T hl (i + 1)
    change laplace T (((i + 1 + 1 : ℕ) : ℝ) * lamL) - laplace T (((i + 2 + 1 : ℕ) : ℝ) * lamL) <
      laplace T (((i + 1 : ℕ) : ℝ) * lamL) - laplace T (((i + 1 + 1 : ℕ) : ℝ) * lamL)
    convert h using 3
  have hcross := tsum_cross_lt (D := mixedU M u p) (U := mixedD M u πHat)
    (A := fun i => -(b * (1 - p) * ((1 - u i) / ((i : ℝ) + 1)))) (L := -Real.log (πHat / p))
    hUpos hDpos hUid.1 hDid.1 hUid.2.2.1 hDid.2.2.1 (by rw [hUid.2.1, ← hDid.2.1])
    (fun i j hij => neg_lt_neg (mul_lt_mul_of_pos_left (avgDrop_strictAnti hfirst hdrops hij)
      (mul_pos hb (by linarith))))
    (fun i => by
      have hgpos := G_pos i u hanti 1 hu1
      have hfac : (0 : ℝ) < b ^ i / (i.factorial : ℝ) := by positivity
      have hπ0 : 0 < πHat := hKhyp.2.1.1
      rw [mixedD, mixedU, poisson_pgfDeriv hb, poisson_pgfDeriv hb,
        Real.log_mul (mul_pos hgpos (pow_pos hπ0 _)).ne' (mul_pos hfac (Real.exp_pos _)).ne',
        Real.log_mul (mul_pos hgpos (pow_pos hp0 _)).ne' (mul_pos hfac (Real.exp_pos _)).ne',
        Real.log_mul hgpos.ne' (pow_pos hπ0 _).ne', Real.log_mul hgpos.ne' (pow_pos hp0 _).ne',
        Real.log_mul hfac.ne' (Real.exp_pos _).ne', Real.log_mul hfac.ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp, Real.log_div hπ0.ne' hp0.ne']
      have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring)
  calc mixedRU M (laplace T) (mean T) lamL lamG (1 - p)
      = lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedU M u p j := hUid.2.2.2
    _ < lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedD M u πHat j :=
        mul_lt_mul_of_pos_left hcross hgm
    _ = mixedRDI M (laplace T) (mean T) lamL lamG πHat := hDid.2.2.2.symm
    _ = 1 := hKhyp.2.2.2.2.1

/-! #### Family 3: Negative Binomial housemates `M ~ NegBin(r, b)` (`b > 0`, `0 < r ≤ 1`) -/

/-- Rising-factorial binomial coefficient `r(r+1)...(r+m-1) / m!`. -/
noncomputable def pochR (r : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ range m, (r + (i : ℝ))) / (m.factorial : ℝ)

lemma pochR_zero (r : ℝ) : pochR r 0 = 1 := by simp [pochR]

lemma pochR_succ (r : ℝ) (m : ℕ) :
    pochR r (m + 1) = pochR r m * (r + (m : ℝ)) / ((m : ℝ) + 1) := by
  rw [pochR, pochR, prod_range_succ, Nat.factorial_succ]; push_cast
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma pochR_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < pochR r m := by
  rw [pochR]
  exact div_pos (prod_pos fun i _ => by positivity) (by positivity)

lemma pochR_add (r : ℝ) (k j : ℕ) :
    pochR r (j + k) * ((j + k).choose k : ℝ) = pochR r k * pochR (r + (k : ℝ)) j := by
  induction j with
  | zero => simp [pochR_zero]
  | succ j ih =>
    have hc : ((j + 1 + k).choose k : ℝ) = ((j + k).choose k : ℝ) * (((j : ℝ) + k + 1) / ((j : ℝ) + 1)) := by
      have h2 : (j + 1 + k).choose k * (j + 1) = (j + k).choose k * (j + 1 + k) := by
        have h3 := Nat.add_one_mul_choose_eq (j + k) j
        have e : j + k - j = k := by omega
        have hs1 : (j + k).choose j = (j + k).choose k := by
          rw [← Nat.choose_symm (show j ≤ j + k by omega), e]
        have hs2 : (j + k + 1).choose (j + 1) = (j + 1 + k).choose k := by
          rw [show j + k + 1 = j + 1 + k by omega, ← Nat.choose_symm (show j + 1 ≤ j + 1 + k by omega)]
          congr 1; omega
        rw [hs1, hs2] at h3
        linarith
      have h2' : ((j + 1 + k).choose k : ℝ) * ((j : ℝ) + 1) = ((j + k).choose k : ℝ) * ((j : ℝ) + k + 1) := by
        have := congrArg (Nat.cast (R := ℝ)) h2
        push_cast at this; linarith
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      rw [← mul_div_assoc, eq_div_iff hj]; linarith
    rw [show j + 1 + k = (j + k) + 1 by omega, pochR_succ r (j + k), pochR_succ (r + (k : ℝ)) j]
    rw [show (j + k) + 1 = j + 1 + k by omega] at *
    rw [hc]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have hjk : (j : ℝ) + k + 1 ≠ 0 := by positivity
    push_cast
    calc pochR r (j + k) * (r + ((j : ℝ) + k)) / ((j : ℝ) + k + 1) *
            (((j + k).choose k : ℝ) * (((j : ℝ) + k + 1) / ((j : ℝ) + 1)))
        = (pochR r (j + k) * ((j + k).choose k : ℝ)) * (r + ((j : ℝ) + k)) / ((j : ℝ) + 1) := by
          field_simp
      _ = pochR r k * pochR (r + (k : ℝ)) j * (r + (k : ℝ) + (j : ℝ)) / ((j : ℝ) + 1) := by
          rw [ih]; ring
      _ = _ := by ring

lemma ascPochhammer_smeval_eq_prod (r : ℝ) (m : ℕ) :
    (ascPochhammer ℕ m).smeval r = ∏ i ∈ range m, (r + (i : ℝ)) := by
  induction m with
  | zero => simp [ascPochhammer_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, prod_range_succ]
    simp [mul_comm]

lemma ring_choose_neg_eq_pochR (r : ℝ) (m : ℕ) :
    Ring.choose (-r) m * (-1 : ℝ) ^ m = pochR r m := by
  have hneg : Ring.choose (-r) m = Int.negOnePow m • Ring.multichoose r m := by
    rw [Ring.multichoose_eq]; exact Ring.choose_neg r m
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hsmul : ((m.factorial : ℕ) : ℝ) * Ring.multichoose r m =
      (ascPochhammer ℕ m).smeval r := by
    have := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
    simpa [nsmul_eq_mul] using this
  have hprod := ascPochhammer_smeval_eq_prod r m
  have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [hneg]
  calc (Int.negOnePow m • Ring.multichoose r m) * (-1 : ℝ) ^ m
      = Ring.multichoose r m * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by
        rw [Int.negOnePow_def, Units.smul_def, zsmul_eq_mul]
        have hu : ((((-1 : ℤˣ) ^ (m : ℤ) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val]; norm_cast
        rw [hu]; ring
    _ = Ring.multichoose r m := by rw [hpow, mul_one]
    _ = (∏ i ∈ range m, (r + (i : ℝ))) / (m.factorial : ℝ) := by
        rw [eq_div_iff hmfac, mul_comm, hsmul, hprod]

/-- Negative binomial series `∑' m, pochR r m * y^m = (1 - y)^(-r)` for `r > 0`, `|y| < 1`. -/
lemma hasSum_pochR {r y : ℝ} (hy : |y| < 1) :
    HasSum (fun m : ℕ => pochR r m * y ^ m) ((1 - y) ^ (-r)) := by
  have hball := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -r)).hasSum
    (y := -y) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_neg, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hy)
  have hsum : HasSum (fun m : ℕ => (binomialSeries ℝ (-r) m) (fun _ => -y)) ((1 - y) ^ (-r)) := by
    have e : (1 : ℝ) + (0 + -y) = 1 - y := by ring
    rwa [e] at hball
  refine hsum.congr_fun fun m => ?_
  rw [binomialSeries_apply]
  simp only [smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (-y) ^ m = (-1 : ℝ) ^ m * y ^ m := by rw [← mul_pow]; congr 1; ring
  rw [e, ← mul_assoc, ring_choose_neg_eq_pochR]

/-- Negative Binomial housemate distribution `M ~ NegBin(r, b)` (`r > 0`, `b > 0`),
with PGF `F(x) = (1 + b(1 - x))^(-r)`. For `r = 1` this yields logarithmic household sizes. -/
noncomputable def negbinLaw (r b : ℝ) (hr : 0 < r) (hb : 0 < b) : HousemateLaw where
  pmf m := (1 + b) ^ (-r) * (pochR r m * (b / (1 + b)) ^ m)
  nonneg m := by
    have h1 : 0 < 1 + b := by linarith
    have h2 : 0 < pochR r m := pochR_pos hr m
    have h3 : 0 ≤ (1 + b) ^ (-r) := Real.rpow_nonneg h1.le _
    positivity
  summable_pmf := by
    have hy : |b / (1 + b)| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; linarith
    exact (hasSum_pochR (r := r) hy).summable.mul_left _
  sum_one := by
    have h1 : 0 < 1 + b := by linarith
    have hy : |b / (1 + b)| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
    rw [tsum_mul_left, (hasSum_pochR (r := r) hy).tsum_eq]
    have e : 1 - b / (1 + b) = (1 + b)⁻¹ := by field_simp; ring
    rw [e, Real.inv_rpow h1.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h1 _).ne']
  summable_mean := by
    have h1 : 0 < 1 + b := by linarith
    have hy : |b / (1 + b)| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
    refine (summable_nat_add_iff 1).mp ?_
    have heq : (fun m => ((m + 1 : ℕ) : ℝ) * ((1 + b) ^ (-r) * (pochR r (m + 1) * (b / (1 + b)) ^ (m + 1)))) =
        fun m => (1 + b) ^ (-r) * (r * (b / (1 + b))) * (pochR (r + 1) m * (b / (1 + b)) ^ m) := by
      ext m
      have hp : pochR r (m + 1) * ((m : ℝ) + 1) = r * pochR (r + 1) m := by
        have := pochR_add r 1 m
        rw [show m + 1 = m + 1 from rfl] at this
        have hc : ((m + 1).choose 1 : ℝ) = (m : ℝ) + 1 := by simp [Nat.choose_one_right]
        have hp1 : pochR r 1 = r := by simp [pochR]
        rw [hc, hp1] at this; exact_mod_cast this
      rw [pow_succ]; push_cast
      linear_combination ((1 + b) ^ (-r) * (b / (1 + b)) ^ m * (b / (1 + b))) * hp
    rw [heq]
    exact (hasSum_pochR (r := r + 1) hy).summable.mul_left _
  has_pos := ⟨1, le_rfl, by
    have h1 : 0 < 1 + b := by linarith
    have h2 : 0 < pochR r 1 := pochR_pos hr 1
    have h3 : 0 < (1 + b) ^ (-r) := Real.rpow_pos_of_pos h1 _
    positivity⟩

lemma negbin_pgfDeriv {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    pgfDeriv (negbinLaw r b hr hb) k x =
      pochR r k * b ^ k * (1 + b * (1 - x)) ^ (-(r + (k : ℝ))) := by
  unfold pgfDeriv negbinLaw
  have h1 : 0 < 1 + b := by linarith
  have hy : |b * x / (1 + b)| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one h1]
    nlinarith
  have hterm : ∀ j, (1 + b) ^ (-r) * (pochR r (j + k) * (b / (1 + b)) ^ (j + k)) *
      ((j + k).choose k : ℝ) * x ^ j =
      (1 + b) ^ (-r) * (pochR r k * (b / (1 + b)) ^ k) *
        (pochR (r + (k : ℝ)) j * (b * x / (1 + b)) ^ j) := by
    intro j
    rw [pow_add, div_pow (b * x), mul_pow b x]
    have ha := pochR_add r k j
    calc (1 + b) ^ (-r) * (pochR r (j + k) * ((b / (1 + b)) ^ j * (b / (1 + b)) ^ k)) *
            ((j + k).choose k : ℝ) * x ^ j
        = (1 + b) ^ (-r) * ((pochR r (j + k) * ((j + k).choose k : ℝ)) *
            ((b / (1 + b)) ^ k * ((b ^ j * x ^ j) / (1 + b) ^ j))) := by
          rw [div_pow b (1 + b) j]; ring
      _ = _ := by rw [ha]; ring
  simp_rw [hterm, tsum_mul_left, (hasSum_pochR (r := r + (k : ℝ)) hy).tsum_eq]
  have he : 1 - b * x / (1 + b) = (1 + b * (1 - x)) / (1 + b) := by field_simp; ring
  have hnum : 0 < 1 + b * (1 - x) := by nlinarith
  rw [he, Real.div_rpow hnum.le h1.le, Real.rpow_neg h1.le (r + (k : ℝ)), div_inv_eq_mul,
    div_pow b (1 + b) k, div_eq_mul_inv (b ^ k), Real.rpow_neg h1.le r,
    ← Real.rpow_natCast (1 + b) k]
  have hpow : (1 + b) ^ (-r) * ((1 + b) ^ (k : ℝ))⁻¹ * (1 + b) ^ (r + (k : ℝ)) = 1 := by
    rw [← Real.rpow_neg h1.le, ← Real.rpow_add h1, ← Real.rpow_add h1]
    have : -r + -(k : ℝ) + (r + (k : ℝ)) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc ((1 + b) ^ r)⁻¹ * (pochR r k * (b ^ k * ((1 + b) ^ (k : ℝ))⁻¹)) *
        ((1 + b * (1 - x)) ^ (-(r + (k : ℝ))) * (1 + b) ^ (r + (k : ℝ)))
      = pochR r k * b ^ k * (1 + b * (1 - x)) ^ (-(r + (k : ℝ))) *
          ((1 + b) ^ (-r) * ((1 + b) ^ (k : ℝ))⁻¹ * (1 + b) ^ (r + (k : ℝ))) := by
        rw [Real.rpow_neg h1.le r]; ring
    _ = _ := by rw [hpow, mul_one]

/-- **Theorem (Negative Binomial housemates, `0 < r ≤ 1`, unconditional)**:
for every `b > 0`, `r ∈ (0, 1]`, every infectious period `T`, and all `lamL, lamG > 0`
with `R_* > 1`, `h̃_D < hC` strictly. Includes logarithmic household sizes (`r = 1`). -/
theorem negbin_le_one_hd_lt_hc {r b : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 < b)
    (T : InfectiousPeriod) {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    (hR : 1 < mixedRstar (negbinLaw r b hr hb) (laplace T) (mean T) lamL lamG) :
    MixedHerdLt (negbinLaw r b hr hb) (laplace T) (mean T) lamL lamG := by
  set M := negbinLaw r b hr hb
  set u := U (laplace T) lamL
  have h0 : laplace T 0 = 1 := laplace_zero T
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (by positivity)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T hl
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hsanti : StrictAnti u := fun i j hij =>
    laplace_strictAnti T (by positivity) (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hl)
  have hule1 : ∀ j, u j < 1 := fun j => lt_of_le_of_lt (hanti (Nat.zero_le j)) hu1
  have hgm : 0 < lamG * mean T := mul_pos hg T.mean_pos
  obtain ⟨hC, κHat, πHat, hChyp, hKhyp, hp0, hpπ, hzmem, _, hlt⟩ :=
    mixed_exists_unique M h0 hu hu1 hanti hgm hR
  refine ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem, hlt ?_⟩
  set p := mixedSurv M (laplace T) lamL πHat
  have hπ0 : 0 < πHat := hKhyp.2.1.1
  have hπ1 : πHat < 1 := hKhyp.2.1.2
  have hp1 : p < 1 := hpπ.trans hπ1
  have hDid := mixed_D_identities M (mT := mean T) (lamG := lamG) h0 hu hu1 hanti hπ0.le hπ1.le
  have hUid := mixed_U_identities M (mT := mean T) (lamG := lamG) hu hu1 hanti hp0.le hp1.le
  have hDpos : ∀ k, 0 < mixedD M u πHat k := fun k => by
    rw [mixedD, negbin_pgfDeriv hr hb k (hu k).le (hule1 k).le]
    have := G_pos k u hanti 1 hu1; have := pochR_pos hr k
    have : 0 < 1 + b * (1 - u k) := by nlinarith [hule1 k]
    positivity
  have hUpos : ∀ k, 0 < mixedU M u p k := fun k => by
    rw [mixedU, negbin_pgfDeriv hr hb k (by linarith [mul_pos hp0 (hu k)]) (by nlinarith [hule1 k])]
    have := G_pos k u hanti 1 hu1; have := pochR_pos hr k
    have h1v : 1 + b * (1 - (1 - p + p * u k)) = 1 + b * p * (1 - u k) := by ring
    rw [h1v]
    have : 0 < 1 + b * p * (1 - u k) := by
      have := mul_pos (mul_pos hb hp0) (sub_pos.mpr (hule1 k)); linarith
    positivity
  let A : ℕ → ℝ := fun i =>
    (1 + (r - 1) / ((i : ℝ) + 1)) * Real.log ((1 + b * (1 - u i)) / (1 + b * p * (1 - u i)))
  have hAinc : StrictMono A := by
    intro i j hij
    have hx := sub_pos.mpr (hule1 i)
    have hy := sub_pos.mpr (hule1 j)
    have hz := sub_pos.mpr (hsanti hij)
    have ht := sub_pos.mpr hp1
    have pi : 0 < (i : ℝ) + 1 := by positivity
    have pj : 0 < (j : ℝ) + 1 := by positivity
    have hplus : 0 < 1 + (r - 1) / ((i : ℝ) + 1) := by
      rw [← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ pi]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hmono : 1 + (r - 1) / ((i : ℝ) + 1) ≤ 1 + (r - 1) / ((j : ℝ) + 1) := by
      apply add_le_add_right
      rw [div_le_div_iff₀ pi pj]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.add_le_add_right hij.le 1) (by linarith)
    have hlo : 1 < (1 + b * (1 - u i)) / (1 + b * p * (1 - u i)) := by
      rw [one_lt_div (by positivity)]; nlinarith [mul_pos (mul_pos hb ht) hx]
    have hhi : (1 + b * (1 - u i)) / (1 + b * p * (1 - u i)) <
        (1 + b * (1 - u j)) / (1 + b * p * (1 - u j)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos (mul_pos hb ht) hz]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmono (Real.log_pos hlo).le)
      (mul_lt_mul_of_pos_left (Real.log_lt_log (zero_lt_one.trans hlo) hhi) (hplus.trans_le hmono))
  have hcross := tsum_cross_lt (D := mixedD M u πHat) (U := mixedU M u p) (A := A)
    (L := Real.log (πHat / p)) hDpos hUpos hDid.1 hUid.1 hDid.2.2.1 hUid.2.2.1
    (by rw [← hDid.2.1, hUid.2.1]) hAinc (fun i => by
      have hgpos := G_pos i u hanti 1 hu1
      have hfac : 0 < pochR r i * b ^ i := mul_pos (pochR_pos hr i) (pow_pos hb i)
      have h1u : 0 < 1 + b * (1 - u i) := by nlinarith [hule1 i]
      have h1pu : 0 < 1 + b * p * (1 - u i) := by nlinarith [hule1 i]
      have h1v : 1 + b * (1 - (1 - p + p * u i)) = 1 + b * p * (1 - u i) := by ring
      rw [mixedD, mixedU, negbin_pgfDeriv hr hb i (hu i).le (hule1 i).le,
        negbin_pgfDeriv hr hb i (by linarith [mul_pos hp0 (hu i)]) (by nlinarith [hule1 i]), h1v,
        Real.log_mul (mul_pos hgpos (pow_pos hp0 _)).ne' (mul_pos hfac (Real.rpow_pos_of_pos h1pu _)).ne',
        Real.log_mul (mul_pos hgpos (pow_pos hπ0 _)).ne' (mul_pos hfac (Real.rpow_pos_of_pos h1u _)).ne',
        Real.log_mul hgpos.ne' (pow_pos hp0 _).ne', Real.log_mul hgpos.ne' (pow_pos hπ0 _).ne',
        Real.log_mul hfac.ne' (Real.rpow_pos_of_pos h1pu _).ne',
        Real.log_mul hfac.ne' (Real.rpow_pos_of_pos h1u _).ne',
        Real.log_pow, Real.log_pow, Real.log_rpow h1pu, Real.log_rpow h1u,
        Real.log_div hπ0.ne' hp0.ne']
      simp only [A, Real.log_div h1u.ne' h1pu.ne']
      have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring)
  calc (1 : ℝ) = mixedRDI M (laplace T) (mean T) lamL lamG πHat := hKhyp.2.2.2.2.1.symm
    _ = lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedD M u πHat j := hDid.2.2.2
    _ < lamG * mean T * ∑' j : ℕ, ((j : ℝ) + 1) * mixedU M u p j :=
        mul_lt_mul_of_pos_left hcross hgm
    _ = mixedRU M (laplace T) (mean T) lamL lamG (1 - p) := hUid.2.2.2.symm

/-- **Corollary (Logarithmic household sizes, finite local rate)**: strict reversal
`h̃_D < hC` holds for every finite `lamL > 0`, `lamG > 0` (`R_* > 1`), and `T`. -/
theorem logarithmic_hd_lt_hc {b : ℝ} (hb : 0 < b) (T : InfectiousPeriod)
    {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    (hR : 1 < mixedRstar (negbinLaw 1 b one_pos hb) (laplace T) (mean T) lamL lamG) :
    MixedHerdLt (negbinLaw 1 b one_pos hb) (laplace T) (mean T) lamL lamG :=
  negbin_le_one_hd_lt_hc one_pos le_rfl hb T hl hg hR


/-!
### Section 6: Universal large-`λ_L` limit criterion & Negative Binomial `r ≥ 1` asymptotics

For any `T : InfectiousPeriod`, let `q₀ = zeroMass T = (T.law {0}).toReal ∈ [0, 1)`.
As `λ_L → ∞`, `laplace T (k * λ_L) → q₀` for every `k ≥ 1`, so
`G (U (laplace T) λ_L) j 1 → (1 - q₀)^j`. Defining the thinned housemate PGF
`thinnedPGF M q₀ x = ∑' m, M.pmf m * (q₀ + (1 - q₀) * x)^m`, `infSurv M q₀ x = x * F_q(x)`,
`infRDI`, and `infRU`:

For any `π_∞ ∈ (0, 1)` with `infRDI M q₀ B π_∞ = 1` (unique by `infRDI_strictMono`),
`large_lamL_limit_criterion` proves `1 < mixedRstar` eventually and:
- `infRU M q₀ B (1 - infSurv M q₀ π_∞) < 1 → ∀ᶠ λ_L in atTop, ∀ hC πHat, ..., hC < h̃_D`.
- `1 < infRU M q₀ B (1 - infSurv M q₀ π_∞) → ∀ᶠ λ_L in atTop, ∀ hC πHat, ..., h̃_D < hC`.
- `infRU M q₀ B (1 - infSurv M q₀ π_∞) = 1 → ∀ ε > 0, ∀ᶠ λ_L in atTop, ∀ hC πHat, ..., |h̃_D - hC| < ε`.

In particular, for `M ~ NegBin(r, b)` with `r > 1` (any `b > 0`, any `T`, any `λ_G > 0` with
`λ_G * E[T_I] * (1 + (1 - q₀) * r * b) > 1`), `large_lamL_negbin_gt` yields `MixedHerdGt`
for all sufficiently large `λ_L`; while at `r = 1`, `negbin_one_limit_eq` yields
`MixedHerdLt` for all `λ_L > 0` together with `|h̃_D - hC| → 0` as `λ_L → ∞` (note `hRinf`
implies `1 < mixedRstar` eventually via `large_lamL_limit_criterion`).
-/

/-- The point mass at zero `q₀ = P(T_I = 0) ∈ [0, 1)`. -/
noncomputable def zeroMass (T : InfectiousPeriod) : ℝ :=
  (T.law {0}).toReal

lemma zeroMass_nonneg (T : InfectiousPeriod) : 0 ≤ zeroMass T := ENNReal.toReal_nonneg

lemma zeroMass_lt_one (T : InfectiousPeriod) : zeroMass T < 1 := by
  have := T.isProb
  have hdisj : Disjoint ({0} : Set ℝ) {t : ℝ | 0 < t} :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by simp at ht1; linarith [Set.mem_ofPred_eq.mp ht2]
  have hunion : T.law ({0} ∪ {t : ℝ | 0 < t}) ≤ 1 := by
    calc T.law ({0} ∪ {t : ℝ | 0 < t}) ≤ T.law Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [measure_union hdisj (measurableSet_lt measurable_const measurable_id)] at hunion
  have hpos := law_pos_measure T
  have hlt : T.law {0} < 1 := by
    by_contra hcon
    have hge : 1 ≤ T.law {0} := not_lt.mp hcon
    have htop : T.law {0} ≠ ⊤ := measure_ne_top _ _
    have : 1 + T.law {t : ℝ | 0 < t} ≤ 1 := le_trans (add_le_add hge le_rfl) hunion
    have : T.law {t : ℝ | 0 < t} = 0 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top this
      rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one] at this
      have hnn : 0 ≤ (T.law {t : ℝ | 0 < t}).toReal := ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right (measure_ne_top _ _)
    exact hpos.ne' this
  unfold zeroMass
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one

/-- `laplace T (k * lamL) → P(T_I = 0)` as `lamL → ∞` for every `k ≥ 1`. -/
lemma tendsto_laplace_atTop (T : InfectiousPeriod) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun lamL : ℝ => laplace T ((k : ℝ) * lamL)) atTop (nhds (zeroMass T)) := by
  have := T.isProb
  let F : ℝ → ℝ → ℝ := fun lamL t => Real.exp (-((k : ℝ) * lamL * t))
  let f : ℝ → ℝ := Set.indicator {0} (fun _ => (1 : ℝ))
  have hdom : Tendsto (fun lamL : ℝ => ∫ t, F lamL t ∂T.law) atTop (nhds (∫ t, f t ∂T.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · refine Eventually.of_forall fun lamL => (by fun_prop : Continuous (F lamL)).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lamL hlam
      filter_upwards [T.nonneg] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ (k : ℝ) * lamL * t := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hlam) ht
      exact Real.exp_le_one_iff.mpr (by linarith)
    · filter_upwards [T.nonneg] with t ht
      rcases ht.eq_or_lt with rfl | htpos
      · change Tendsto (fun lamL : ℝ => Real.exp (-((k : ℝ) * lamL * 0))) atTop (nhds (Set.indicator {0} (fun _ => (1 : ℝ)) 0))
        simp only [mul_zero, neg_zero, Real.exp_zero, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ))]
        exact tendsto_const_nhds
      · have hne : t ≠ 0 := htpos.ne'
        have hnot : t ∉ ({0} : Set ℝ) := Set.mem_singleton_iff.not.mpr hne
        change Tendsto (fun lamL : ℝ => Real.exp (-((k : ℝ) * lamL * t))) atTop
          (nhds (Set.indicator {0} (fun _ => (1 : ℝ)) t))
        rw [Set.indicator_of_notMem hnot]
        have hlin : Tendsto (fun lamL : ℝ => -((k : ℝ) * lamL * t)) atTop atBot := by
          have hpos : 0 < (k : ℝ) * t := mul_pos (by exact_mod_cast hk) htpos
          exact tendsto_neg_atTop_atBot.comp ((tendsto_id.const_mul_atTop hpos).congr fun x => by dsimp only [id_eq]; ring)
        exact (Real.tendsto_exp_atBot.comp hlin).congr fun _ => rfl
  have hf_int : ∫ t, f t ∂T.law = zeroMass T := by
    simp only [f, zeroMass, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one, Measure.real]
  rw [hf_int] at hdom
  exact hdom

/-- `G (U (laplace T) lamL) j 1 → (1 - zeroMass T)^j` as `lamL → ∞`. -/
lemma tendsto_G_atTop (T : InfectiousPeriod) (j : ℕ) :
    Tendsto (fun lamL : ℝ => G (U (laplace T) lamL) j 1) atTop (nhds ((1 - zeroMass T) ^ j)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have heq : (fun lamL : ℝ => G (U (laplace T) lamL) j 1) =
        fun lamL : ℝ => 1 - ∑ i ∈ range j, (j.choose i : ℝ) *
          U (laplace T) lamL i ^ (j - i) * G (U (laplace T) lamL) i 1 := by
      ext lamL; rw [G_eq, one_pow]
    rw [heq]
    have hlim : Tendsto (fun lamL : ℝ => 1 - ∑ i ∈ range j, (j.choose i : ℝ) *
          U (laplace T) lamL i ^ (j - i) * G (U (laplace T) lamL) i 1) atTop
        (nhds (1 - ∑ i ∈ range j, (j.choose i : ℝ) *
          zeroMass T ^ (j - i) * (1 - zeroMass T) ^ i)) := by
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun i hi => ?_)
      have h1 : Tendsto (fun lamL : ℝ => U (laplace T) lamL i) atTop (nhds (zeroMass T)) :=
        tendsto_laplace_atTop T (Nat.succ_pos i)
      exact ((h1.pow (j - i)).const_mul _).mul (ih i (mem_range.mp hi))
    have hval : 1 - ∑ i ∈ range j, (j.choose i : ℝ) *
        zeroMass T ^ (j - i) * (1 - zeroMass T) ^ i = (1 - zeroMass T) ^ j := by
      have hg := G_eq (fun _ => zeroMass T) j 1
      rw [G_const, one_pow] at hg
      convert hg.symm using 2
      refine sum_congr rfl fun i _ => ?_
      rw [G_const]
    rwa [hval] at hlim

/-- Helper: `∑ j ∈ range (m + 1), (j + 1) * C(m, j) * a^j * q^(m - j) = (a + q)^m + m * a * (a + q)^(m - 1)`. -/
lemma sum_succ_choose_pow (m : ℕ) (a q : ℝ) :
    ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * a ^ j * q ^ (m - j)) =
      (a + q) ^ m + (m : ℝ) * a * (a + q) ^ (m - 1) := by
  have h1 : ∑ j ∈ range (m + 1), (m.choose j : ℝ) * a ^ j * q ^ (m - j) = (a + q) ^ m := by
    rw [add_pow]; exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ j ∈ range (m + 1), (j : ℝ) * ((m.choose j : ℝ) * a ^ j * q ^ (m - j)) =
      (m : ℝ) * a * (a + q) ^ (m - 1) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, add_pow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hc := choose_shift m j
      rw [pow_succ a j, Nat.add_sub_add_right]
      push_cast
      linear_combination (a ^ j * a * q ^ (m - j)) * hc
  have hsplit : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * a ^ j * q ^ (m - j)) =
      (∑ j ∈ range (m + 1), (j : ℝ) * ((m.choose j : ℝ) * a ^ j * q ^ (m - j))) +
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * a ^ j * q ^ (m - j) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [hsplit, h1, h2]; ring

/-- Thinned housemate PGF `F_q(x) = ∑' m, M.pmf m * (q + (1 - q) * x)^m`. -/
noncomputable def thinnedPGF (M : HousemateLaw) (q x : ℝ) : ℝ :=
  ∑' m : ℕ, M.pmf m * (q + (1 - q) * x) ^ m

/-- Unscaled derivative `∑' m, M.pmf m * m * (q + (1 - q) * x)^(m - 1)`. -/
noncomputable def thinnedPGFDerivRaw (M : HousemateLaw) (q x : ℝ) : ℝ :=
  ∑' m : ℕ, M.pmf m * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)

/-- Population mean number of housemates `E[M]`. -/
noncomputable def meanM (M : HousemateLaw) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * M.pmf m

/-- Second factorial moment `E[M (M - 1)]`. -/
noncomputable def factM2 (M : HousemateLaw) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * ((m : ℝ) - 1) * M.pmf m

/-- Variance `Var(M) = E[M^2] - (E[M])^2`. -/
noncomputable def varM (M : HousemateLaw) : ℝ :=
  (∑' m : ℕ, (m : ℝ) ^ 2 * M.pmf m) - meanM M ^ 2

/-- Limiting surviving fraction `p_∞(x) = x * F_q(x)` as `lamL → ∞`. -/
noncomputable def infSurv (M : HousemateLaw) (q x : ℝ) : ℝ :=
  x * thinnedPGF M q x

/-- Limiting disease-induced threshold `R_{DI,∞}(x)` as `lamL → ∞`. -/
noncomputable def infRDI (M : HousemateLaw) (q B x : ℝ) : ℝ :=
  B * (x * thinnedPGF M q x + (1 - q) * x ^ 2 * thinnedPGFDerivRaw M q x)

/-- Limiting vaccine-induced threshold `R_{U,∞}(c)` as `lamL → ∞`. -/
noncomputable def infRU (M : HousemateLaw) (q B c : ℝ) : ℝ :=
  B * (1 - c) * (1 + (1 - c) * (1 - q) * meanM M)

/-- Pointwise convergence of `mixedSurv`, `mixedRDI`, `mixedRU` to `infSurv`, `infRDI`, `infRU` as `lamL → ∞`. -/
lemma tendsto_mixedSurv_atTop (M : HousemateLaw) (T : InfectiousPeriod) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun lamL : ℝ => mixedSurv M (laplace T) lamL x) atTop (nhds (infSurv M (zeroMass T) x)) := by
  set q := zeroMass T
  have hq0 : 0 ≤ q := zeroMass_nonneg T
  have hq1 : q < 1 := zeroMass_lt_one T
  have hrow : ∀ lamL > 0, mixedSurv M (laplace T) lamL x = ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m x :=
    fun lamL _ => tsum_congr fun m => by rw [infectedFrac_eq _ _ _ m (laplace_zero T), sub_sub_cancel]; rfl
  have hlim_sum : Tendsto (fun lamL : ℝ => ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m x) atTop
      (nhds (∑' m : ℕ, M.pmf m * (x * (q + (1 - q) * x) ^ m))) := by
    refine tendsto_tsum_of_dominated_convergence M.summable_pmf ?_ ?_
    · intro m
      have hPf : Tendsto (fun lamL : ℝ => Pf (U (laplace T) lamL) m x) atTop
          (nhds (∑ j ∈ range (m + 1), (m.choose j : ℝ) * q ^ (m - j) * (1 - q) ^ j * x ^ (j + 1))) := by
        unfold Pf w
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (((tendsto_laplace_atTop T (Nat.succ_pos j)).pow (m - j)).const_mul _).mul
          (tendsto_G_atTop T j) |>.mul_const _
      have hval : ∑ j ∈ range (m + 1), (m.choose j : ℝ) * q ^ (m - j) * (1 - q) ^ j * x ^ (j + 1) =
          x * (q + (1 - q) * x) ^ m := by
        rw [add_comm q, add_pow, mul_sum]
        refine sum_congr rfl fun j _ => by rw [mul_pow, pow_succ]; ring
      rw [hval] at hPf
      exact hPf.const_mul (M.pmf m)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam m
      have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
      have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
      have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
        laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (Pf_nonneg hu hu1 hanti m hx))]
      have := Pf_le_one hu hu1 hanti m hx hx1
      have := M.nonneg m; nlinarith
  have heq_lim : (∑' m : ℕ, M.pmf m * (x * (q + (1 - q) * x) ^ m)) = infSurv M q x := by
    unfold infSurv thinnedPGF
    rw [← tsum_mul_left]; exact tsum_congr fun m => by ring
  rw [heq_lim] at hlim_sum
  exact hlim_sum.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam; exact (hrow lamL hlam).symm)

lemma tendsto_mixedRDI_atTop (M : HousemateLaw) (T : InfectiousPeriod) {lamG x : ℝ}
    (hg : 0 < lamG) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun lamL : ℝ => mixedRDI M (laplace T) (mean T) lamL lamG x) atTop
      (nhds (infRDI M (zeroMass T) (lamG * mean T) x)) := by
  set q := zeroMass T
  set B := lamG * mean T
  have hB : 0 < B := mul_pos hg T.mean_pos
  have hq0 : 0 ≤ q := zeroMass_nonneg T
  have hq1 : q < 1 := zeroMass_lt_one T
  have hrow : ∀ lamL > 0, mixedRDI M (laplace T) (mean T) lamL lamG x =
      ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m x) :=
    fun lamL _ => tsum_congr fun m => by rw [RDI_eq _ _ _ _ _ m]; rfl
  have hlim_sum : Tendsto (fun lamL : ℝ => ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m x)) atTop
      (nhds (∑' m : ℕ, M.pmf m * (B * (x * (q + (1 - q) * x) ^ m + (1 - q) * x ^ 2 * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1))))) := by
    refine tendsto_tsum_of_dominated_convergence (M.summable_succ.mul_right B) ?_ ?_
    · intro m
      have hEf : Tendsto (fun lamL : ℝ => Ef (U (laplace T) lamL) m x) atTop
          (nhds (∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * q ^ (m - j) * (1 - q) ^ j * x ^ (j + 1)))) := by
        unfold Ef w
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (((((tendsto_laplace_atTop T (Nat.succ_pos j)).pow (m - j)).const_mul _).mul
          (tendsto_G_atTop T j)).mul_const _).const_mul _
      have hval : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * q ^ (m - j) * (1 - q) ^ j * x ^ (j + 1)) =
          x * (q + (1 - q) * x) ^ m + (1 - q) * x ^ 2 * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1) := by
        have hs := sum_succ_choose_pow m ((1 - q) * x) q
        have hfac : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * q ^ (m - j) * (1 - q) ^ j * x ^ (j + 1)) =
            x * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * ((1 - q) * x) ^ j * q ^ (m - j)) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [mul_pow, pow_succ]; ring
        rw [hfac, hs, add_comm ((1 - q) * x) q]; ring
      rw [hval] at hEf
      exact (hEf.const_mul B).const_mul (M.pmf m)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam m
      have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
      have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
      have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
        laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (mul_nonneg hB.le (Ef_nonneg hu hu1 hanti m hx)))]
      have hle := Ef_le hu hu1 hanti m hx hx1
      have hpmf := M.nonneg m
      have : B * Ef (U (laplace T) lamL) m x ≤ B * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hle hB.le
      calc M.pmf m * (B * Ef (U (laplace T) lamL) m x)
          ≤ M.pmf m * (B * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left this hpmf
        _ = M.pmf m * ((m : ℝ) + 1) * B := by ring
  have hs1 : Summable (fun m : ℕ => M.pmf m * (q + (1 - q) * x) ^ m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith) m))
      (fun m => by
        have h1 : (q + (1 - q) * x) ^ m ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
        have := M.nonneg m; nlinarith) M.summable_pmf
  have hs2 : Summable (fun m : ℕ => M.pmf m * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)) (pow_nonneg (by nlinarith) _))
      (fun m => by
        have h1 : (q + (1 - q) * x) ^ (m - 1) ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
        have h2 : 0 ≤ M.pmf m * (m : ℝ) := mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)
        exact mul_le_of_le_one_right h2 h1) (M.summable_mean.congr fun m => by ring)
  have heq_lim : (∑' m : ℕ, M.pmf m * (B * (x * (q + (1 - q) * x) ^ m + (1 - q) * x ^ 2 * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)))) =
      infRDI M q B x := by
    unfold infRDI thinnedPGF thinnedPGFDerivRaw
    have hsplit : (fun m : ℕ => M.pmf m * (B * (x * (q + (1 - q) * x) ^ m + (1 - q) * x ^ 2 * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)))) =
        fun m : ℕ => (B * x) * (M.pmf m * (q + (1 - q) * x) ^ m) +
          (B * (1 - q) * x ^ 2) * (M.pmf m * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)) := by
      ext m; ring
    rw [hsplit, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left]; ring
  rw [heq_lim] at hlim_sum
  exact hlim_sum.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam; exact (hrow lamL hlam).symm)

lemma tendsto_mixedRU_atTop (M : HousemateLaw) (T : InfectiousPeriod) {lamG c : ℝ}
    (hg : 0 < lamG) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun lamL : ℝ => mixedRU M (laplace T) (mean T) lamL lamG c) atTop
      (nhds (infRU M (zeroMass T) (lamG * mean T) c)) := by
  set q := zeroMass T
  set B := lamG * mean T
  have hB : 0 < B := mul_pos hg T.mean_pos
  have hq0 : 0 ≤ q := zeroMass_nonneg T
  have hq1 : q < 1 := zeroMass_lt_one T
  have hrow : ∀ lamL > 0, mixedRU M (laplace T) (mean T) lamL lamG c =
      ∑' m : ℕ, M.pmf m * (B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m c j) :=
    fun lamL _ => tsum_congr fun m => by rw [RU_eq _ _ _ _ _ m]
  have hlim_sum : Tendsto (fun lamL : ℝ => ∑' m : ℕ, M.pmf m * (B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m c j)) atTop
      (nhds (∑' m : ℕ, M.pmf m * (B * ((1 - c) * (1 + (m : ℝ) * (1 - c) * (1 - q)))))) := by
    refine tendsto_tsum_of_dominated_convergence (M.summable_succ.mul_right B) ?_ ?_
    · intro m
      have hvw : Tendsto (fun lamL : ℝ => ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m c j) atTop
          (nhds (∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * (1 - q) ^ j *
            ((1 - c) ^ (j + 1) * (c + (1 - c) * q) ^ (m - j))))) := by
        unfold vw
        refine tendsto_finsetSum _ fun j _ => ?_
        have h1 : Tendsto (fun lamL : ℝ => (1 - c) ^ (j + 1) * (c + (1 - c) * U (laplace T) lamL j) ^ (m - j)) atTop
            (nhds ((1 - c) ^ (j + 1) * (c + (1 - c) * q) ^ (m - j))) :=
          ((tendsto_const_nhds.add ((tendsto_laplace_atTop T (Nat.succ_pos j)).const_mul _)).pow _).const_mul _
        exact (((tendsto_G_atTop T j).const_mul _).mul h1).const_mul _
      have hval : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * (1 - q) ^ j *
            ((1 - c) ^ (j + 1) * (c + (1 - c) * q) ^ (m - j))) =
          (1 - c) * (1 + (m : ℝ) * (1 - c) * (1 - q)) := by
        have hs := sum_succ_choose_pow m ((1 - q) * (1 - c)) (c + (1 - c) * q)
        have hsum1 : (1 - q) * (1 - c) + (c + (1 - c) * q) = 1 := by ring
        rw [hsum1, one_pow, one_pow] at hs
        have hfac : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * ((m.choose j : ℝ) * (1 - q) ^ j *
            ((1 - c) ^ (j + 1) * (c + (1 - c) * q) ^ (m - j))) =
            (1 - c) * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) *
              ((m.choose j : ℝ) * ((1 - q) * (1 - c)) ^ j * (c + (1 - c) * q) ^ (m - j)) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [mul_pow, pow_succ]; ring
        rw [hfac, hs]; ring
      rw [hval] at hvw
      exact (hvw.const_mul B).const_mul (M.pmf m)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam m
      have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
      have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
      have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
        laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (mul_nonneg hB.le (vw_moment_nonneg hu hu1 hanti m hc hc1)))]
      have hle := vw_moment_le hu hu1 hanti m hc hc1
      have hpmf := M.nonneg m
      have : B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m c j ≤ B * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hle hB.le
      calc M.pmf m * (B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m c j)
          ≤ M.pmf m * (B * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left this hpmf
        _ = M.pmf m * ((m : ℝ) + 1) * B := by ring
  have heq_lim : (∑' m : ℕ, M.pmf m * (B * ((1 - c) * (1 + (m : ℝ) * (1 - c) * (1 - q))))) = infRU M q B c := by
    unfold infRU meanM
    have hsplit : (fun m : ℕ => M.pmf m * (B * ((1 - c) * (1 + (m : ℝ) * (1 - c) * (1 - q))))) =
        fun m : ℕ => (B * (1 - c)) * M.pmf m + (B * (1 - c) ^ 2 * (1 - q)) * ((m : ℝ) * M.pmf m) := by
      ext m; ring
    rw [hsplit, (M.summable_pmf.mul_left _).tsum_add (M.summable_mean.mul_left _),
      tsum_mul_left, tsum_mul_left, M.sum_one]; ring
  rw [heq_lim] at hlim_sum
  exact hlim_sum.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlam; exact (hrow lamL hlam).symm)

lemma meanM_pos (M : HousemateLaw) : 0 < meanM M := by
  obtain ⟨m₀, hm₀1, hm₀pos⟩ := M.has_pos
  unfold meanM
  exact lt_of_lt_of_le (mul_pos (by exact_mod_cast hm₀1) hm₀pos)
    (M.summable_mean.le_tsum m₀ fun m _ => mul_nonneg (Nat.cast_nonneg m) (M.nonneg m))

lemma thinnedPGF_pos (M : HousemateLaw) {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < thinnedPGF M q x := by
  obtain ⟨m₀, _, hm₀pos⟩ := M.has_pos
  have hs : Summable (fun m : ℕ => M.pmf m * (q + (1 - q) * x) ^ m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith) m))
      (fun m => by
        have := M.nonneg m
        have hpos : 0 < q + (1 - q) * x := by nlinarith
        have hle : (q + (1 - q) * x) ^ m ≤ 1 := pow_le_one₀ hpos.le (by nlinarith)
        nlinarith) M.summable_pmf
  unfold thinnedPGF
  exact lt_of_lt_of_le (mul_pos hm₀pos (pow_pos (by nlinarith) m₀))
    (hs.le_tsum m₀ fun m _ => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith) m))

lemma infSurv_mono (M : HousemateLaw) {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    infSurv M q x ≤ infSurv M q y := by
  have hs : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (q + (1 - q) * z) ^ m) :=
    fun z hz => Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hz.1]) m))
      (fun m => by
        have := M.nonneg m
        have hle : (q + (1 - q) * z) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hz.1]) (by nlinarith [hz.2])
        nlinarith) M.summable_pmf
  unfold infSurv thinnedPGF
  have hF : (∑' m : ℕ, M.pmf m * (q + (1 - q) * x) ^ m) ≤ ∑' m : ℕ, M.pmf m * (q + (1 - q) * y) ^ m :=
    (hs x ⟨hx, hxy.trans hy1⟩).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by nlinarith) (by nlinarith) m) (M.nonneg m)) (hs y ⟨hx.trans hxy, hy1⟩)
  exact mul_le_mul hxy hF (tsum_nonneg fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith) m)) (hx.trans hxy)

lemma infRDI_strictMono (M : HousemateLaw) {q B x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : 0 < B)
    (hx : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    infRDI M q B x < infRDI M q B y := by
  obtain ⟨m₀, hm₀1, hm₀pos⟩ := M.has_pos
  have hs1 : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (q + (1 - q) * z) ^ m) :=
    fun z hz => Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hz.1]) m))
      (fun m => by
        have := M.nonneg m
        have hle : (q + (1 - q) * z) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hz.1]) (by nlinarith [hz.2])
        nlinarith) M.summable_pmf
  have hs2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (m : ℝ) * (q + (1 - q) * z) ^ (m - 1)) :=
    fun z hz => Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)) (pow_nonneg (by nlinarith [hz.1]) _))
      (fun m => by
        have h2 : 0 ≤ M.pmf m * (m : ℝ) := mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)
        have hle : (q + (1 - q) * z) ^ (m - 1) ≤ 1 := pow_le_one₀ (by nlinarith [hq0, hq1, hz.1, hz.2]) (by nlinarith [hq0, hq1, hz.1, hz.2])
        exact mul_le_of_le_one_right h2 hle) (M.summable_mean.congr fun m => by ring)
  have h1 : x * thinnedPGF M q x < y * thinnedPGF M q y := by
    unfold thinnedPGF
    have hF_le : (∑' m : ℕ, M.pmf m * (q + (1 - q) * x) ^ m) ≤ ∑' m : ℕ, M.pmf m * (q + (1 - q) * y) ^ m :=
      (hs1 x ⟨hx, hxy.le.trans hy1⟩).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by nlinarith) (by nlinarith) m) (M.nonneg m)) (hs1 y ⟨hx.trans hxy.le, hy1⟩)
    have hFy_pos : 0 < ∑' m : ℕ, M.pmf m * (q + (1 - q) * y) ^ m :=
      lt_of_lt_of_le (mul_pos hm₀pos (pow_pos (by nlinarith) m₀))
        ((hs1 y ⟨hx.trans hxy.le, hy1⟩).le_tsum m₀ fun m _ => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith) m))
    calc x * (∑' m : ℕ, M.pmf m * (q + (1 - q) * x) ^ m)
        ≤ x * (∑' m : ℕ, M.pmf m * (q + (1 - q) * y) ^ m) := mul_le_mul_of_nonneg_left hF_le hx
      _ < y * (∑' m : ℕ, M.pmf m * (q + (1 - q) * y) ^ m) := mul_lt_mul_of_pos_right hxy hFy_pos
  have h2 : x ^ 2 * thinnedPGFDerivRaw M q x ≤ y ^ 2 * thinnedPGFDerivRaw M q y := by
    unfold thinnedPGFDerivRaw
    have hF_le : (∑' m : ℕ, M.pmf m * (m : ℝ) * (q + (1 - q) * x) ^ (m - 1)) ≤
        ∑' m : ℕ, M.pmf m * (m : ℝ) * (q + (1 - q) * y) ^ (m - 1) :=
      (hs2 x ⟨hx, hxy.le.trans hy1⟩).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by nlinarith) (by nlinarith) _) (mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)))
        (hs2 y ⟨hx.trans hxy.le, hy1⟩)
    exact mul_le_mul (pow_le_pow_left₀ hx hxy.le 2) hF_le
      (tsum_nonneg fun m => mul_nonneg (mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)) (pow_nonneg (by nlinarith) _))
      (by positivity)
  unfold infRDI
  have : (1 - q) * x ^ 2 * thinnedPGFDerivRaw M q x ≤ (1 - q) * y ^ 2 * thinnedPGFDerivRaw M q y := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - q by linarith); linarith
  exact mul_lt_mul_of_pos_left (by linarith) hB

lemma infRU_strictAnti (M : HousemateLaw) {q B c d : ℝ} (hq1 : q < 1) (hB : 0 < B)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    infRU M q B d < infRU M q B c := by
  have _ := hc
  have hm := meanM_pos M
  unfold infRU
  have h1 : 0 ≤ 1 - d := by linarith
  have hfac1 : 1 - d < 1 - c := by linarith
  have hqpos : 0 < (1 - q) * meanM M := mul_pos (by linarith) hm
  have hfac2 : 1 + (1 - d) * (1 - q) * meanM M < 1 + (1 - c) * (1 - q) * meanM M := by
    have := mul_lt_mul_of_pos_right hfac1 hqpos; linarith
  have hprod : (1 - d) * (1 + (1 - d) * (1 - q) * meanM M) < (1 - c) * (1 + (1 - c) * (1 - q) * meanM M) :=
    calc (1 - d) * (1 + (1 - d) * (1 - q) * meanM M)
        ≤ (1 - d) * (1 + (1 - c) * (1 - q) * meanM M) := mul_le_mul_of_nonneg_left hfac2.le (by linarith)
      _ < (1 - c) * (1 + (1 - c) * (1 - q) * meanM M) := mul_lt_mul_of_pos_right hfac1 (by
          have : 0 ≤ (1 - c) * ((1 - q) * meanM M) := mul_nonneg (by linarith) hqpos.le
          linarith)
  rw [mul_assoc B, mul_assoc B]
  exact mul_lt_mul_of_pos_left hprod hB

lemma infRDI_continuousOn (M : HousemateLaw) {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ContinuousOn (infRDI M q B) (Set.Icc 0 1) := by
  have hc1 : ContinuousOn (thinnedPGF M q) (Set.Icc 0 1) :=
    continuousOn_tsum (fun m => by fun_prop) M.summable_pmf fun m x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hx.1]) m))]
      have hle : (q + (1 - q) * x) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hx.1]) (by nlinarith [hx.2])
      have := M.nonneg m; nlinarith
  have hc2 : ContinuousOn (thinnedPGFDerivRaw M q) (Set.Icc 0 1) :=
    continuousOn_tsum (fun m => by fun_prop) M.summable_mean fun m x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)) (pow_nonneg (by nlinarith [hx.1]) _))]
      have hle : (q + (1 - q) * x) ^ (m - 1) ≤ 1 := pow_le_one₀ (by nlinarith [hx.1]) (by nlinarith [hx.2])
      have h2 : 0 ≤ M.pmf m * (m : ℝ) := mul_nonneg (M.nonneg m) (Nat.cast_nonneg m)
      nlinarith
  unfold infRDI
  fun_prop (disch := assumption)

/-- **Theorem (Universal large-`λ_L` herd-immunity limit and comparison criterion)**:
for any `HousemateLaw` `M`, any `T : InfectiousPeriod` with `q = P(T_I = 0) < 1`, and any
`λ_G > 0` with `B * (1 + (1 - q) * E[M]) > 1` (where `B = λ_G * E[T_I]`):
1. `R_* > 1` eventually as `λ_L → ∞`.
2. Letting `π_∞ ∈ (0, 1)` be the unique root of `infRDI M q B π_∞ = 1` and
   `p_∞ = π_∞ * F_q(π_∞)`, if `infRU M q B (1 - p_∞) < 1` then eventually
   `h_C(λ_L) < h̃_D(λ_L)`; if `1 < infRU M q B (1 - p_∞)` then eventually
   `h̃_D(λ_L) < h_C(λ_L)`; and if `infRU M q B (1 - p_∞) = 1` then
   `h̃_D(λ_L) - h_C(λ_L) → 0`. -/
theorem large_lamL_limit_criterion (M : HousemateLaw) (T : InfectiousPeriod) {lamG : ℝ}
    (hg : 0 < lamG)
    (hRinf : 1 < lamG * mean T * (1 + (1 - zeroMass T) * meanM M)) :
    let q := zeroMass T
    let B := lamG * mean T
    (∀ᶠ lamL in atTop, 1 < mixedRstar M (laplace T) (mean T) lamL lamG) ∧
    ∃ πInf : ℝ, πInf ∈ Set.Ioo (0 : ℝ) 1 ∧ infRDI M q B πInf = 1 ∧
      let pInf := infSurv M q πInf
      (infRU M q B (1 - pInf) < 1 →
        ∀ᶠ lamL in atTop, ∀ hC πHat : ℝ,
          hC ∈ Set.Ioo (0 : ℝ) 1 → mixedRU M (laplace T) (mean T) lamL lamG hC = 1 →
          πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
          hC < 1 - mixedSurv M (laplace T) lamL πHat) ∧
      (1 < infRU M q B (1 - pInf) →
        ∀ᶠ lamL in atTop, ∀ hC πHat : ℝ,
          hC ∈ Set.Ioo (0 : ℝ) 1 → mixedRU M (laplace T) (mean T) lamL lamG hC = 1 →
          πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
          1 - mixedSurv M (laplace T) lamL πHat < hC) ∧
      (infRU M q B (1 - pInf) = 1 →
        ∀ ε > 0, ∀ᶠ lamL in atTop, ∀ hC πHat : ℝ,
          hC ∈ Set.Ioo (0 : ℝ) 1 → mixedRU M (laplace T) (mean T) lamL lamG hC = 1 →
          πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
          |(1 - mixedSurv M (laplace T) lamL πHat) - hC| < ε) := by
  intro q B
  have hB : 0 < B := mul_pos hg T.mean_pos
  have hq0 : 0 ≤ q := zeroMass_nonneg T
  have hq1 : q < 1 := zeroMass_lt_one T
  have hRDI1 : infRDI M q B 1 = B * (1 + (1 - q) * meanM M) := by
    unfold infRDI thinnedPGF thinnedPGFDerivRaw meanM
    have h1 : (∑' m : ℕ, M.pmf m * (q + (1 - q) * 1) ^ m) = 1 := by
      have : (fun m : ℕ => M.pmf m * (q + (1 - q) * 1) ^ m) = M.pmf := by ext m; simp
      rw [this, M.sum_one]
    have h2 : (∑' m : ℕ, M.pmf m * (m : ℝ) * (q + (1 - q) * 1) ^ (m - 1)) = ∑' m : ℕ, (m : ℝ) * M.pmf m :=
      tsum_congr fun m => by simp [mul_comm]
    rw [h1, h2]; ring
  have hRDI0 : infRDI M q B 0 = 0 := by unfold infRDI; simp
  have hRU_ev : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun lamL : ℝ => mixedRU M (laplace T) (mean T) lamL lamG c) atTop (nhds (infRU M q B c)) :=
    fun c hc => tendsto_mixedRU_atTop M T hg hc.1 hc.2
  have hRstar_ev : ∀ᶠ lamL in atTop, 1 < mixedRstar M (laplace T) (mean T) lamL lamG := by
    have h0 := hRU_ev 0 ⟨le_rfl, zero_le_one⟩
    have hRU0 : infRU M q B 0 = B * (1 + (1 - q) * meanM M) := by unfold infRU; ring
    rw [hRU0] at h0
    have hev := (tendsto_order.mp h0).1 1 hRinf
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlt hlam
    have hRs_eq : mixedRstar M (laplace T) (mean T) lamL lamG =
        mixedRU M (laplace T) (mean T) lamL lamG 0 := by
      unfold mixedRstar mixedRU
      refine tsum_congr fun m => ?_
      congr 1
      have h1 := RDI_eq (laplace T) (mean T) lamL lamG 1 m
      have h2 := RU_eq (laplace T) (mean T) lamL lamG 0 m
      have hE1 : Ef (U (laplace T) lamL) m 1 = mu (laplace T) lamL (m + 1) := by
        rw [mu_succ, ← sum_succ_w, Ef]
        exact sum_congr rfl fun j _ => by rw [one_pow, mul_one]
      have hV0 : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m 0 j =
          Ef (U (laplace T) lamL) m 1 := by
        rw [Ef]; refine sum_congr rfl fun j _ => by
          rw [vw, w, sub_zero, one_pow, one_mul, zero_add, one_mul]; ring
      rw [h2, hV0, hE1, Rstar]; ring
    rwa [hRs_eq]
  obtain ⟨πInf, hπmem, hπeq⟩ := intermediate_value_Ioo (zero_le_one' ℝ) (infRDI_continuousOn M hq0 hq1)
    (show (1 : ℝ) ∈ Set.Ioo (infRDI M q B 0) (infRDI M q B 1) by
      rw [hRDI0, hRDI1]; exact ⟨one_pos, hRinf⟩)
  -- Root convergence helper: πHat(lamL) → πInf, and hence 1 - mixedSurv(lamL, πHat) → 1 - pInf
  have hpInf_pos : 0 < infSurv M q πInf := by
    unfold infSurv
    have hFpos : 0 < thinnedPGF M q πInf := by
      obtain ⟨m₀, _, hm₀⟩ := M.has_pos
      have hs : Summable (fun m : ℕ => M.pmf m * (q + (1 - q) * πInf) ^ m) :=
        Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hπmem.1]) m))
          (fun m => by
            have := M.nonneg m
            have hle : (q + (1 - q) * πInf) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hπmem.1]) (by nlinarith [hπmem.2])
            nlinarith) M.summable_pmf
      exact lt_of_lt_of_le (mul_pos hm₀ (pow_pos (by nlinarith [hπmem.1]) m₀))
        (hs.le_tsum m₀ fun m _ => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hπmem.1]) m))
    exact mul_pos hπmem.1 hFpos
  have hpInf_lt : infSurv M q πInf < 1 := by
    unfold infSurv
    have hFle : thinnedPGF M q πInf ≤ 1 := by
      calc thinnedPGF M q πInf ≤ ∑' m : ℕ, M.pmf m :=
            (Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hπmem.1]) m))
              (fun m => by
                have := M.nonneg m
                have hle : (q + (1 - q) * πInf) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hπmem.1]) (by nlinarith [hπmem.2])
                nlinarith) M.summable_pmf).tsum_le_tsum (fun m => by
              have hle : (q + (1 - q) * πInf) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hπmem.1]) (by nlinarith [hπmem.2])
              exact mul_le_of_le_one_right (M.nonneg m) hle) M.summable_pmf
        _ = 1 := M.sum_one
    linarith [mul_le_of_le_one_right hπmem.1.le (by linarith : thinnedPGF M q πInf ≤ 1), hπmem.2]
  have hS_cont : ContinuousOn (infSurv M q) (Set.Icc 0 1) := by
    have hc : ContinuousOn (thinnedPGF M q) (Set.Icc 0 1) :=
      continuousOn_tsum (fun m => by fun_prop) M.summable_pmf fun m x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (pow_nonneg (by nlinarith [hx.1]) m))]
        have hle : (q + (1 - q) * x) ^ m ≤ 1 := pow_le_one₀ (by nlinarith [hx.1]) (by nlinarith [hx.2])
        have := M.nonneg m; nlinarith
    exact continuousOn_id.mul hc
  have hD_ev_bracket : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < πInf → πInf < x₂ → x₂ < 1 →
      ∀ᶠ lamL in atTop, ∀ πHat : ℝ,
        πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
        x₁ < πHat ∧ πHat < x₂ := by
    intro x₁ x₂ hx1 hx1π hπx2 hx2
    have hl1 : infRDI M q B x₁ < 1 := by rw [← hπeq]; exact infRDI_strictMono M hq0 hq1 hB hx1.le hx1π hπmem.2.le
    have hl2 : 1 < infRDI M q B x₂ := by rw [← hπeq]; exact infRDI_strictMono M hq0 hq1 hB hπmem.1.le hπx2 hx2.le
    have h1 := (tendsto_order.mp (tendsto_mixedRDI_atTop M T hg hx1.le (hx1π.trans hπmem.2).le)).2 1 hl1
    have h2 := (tendsto_order.mp (tendsto_mixedRDI_atTop M T hg (hπmem.1.trans hπx2).le hx2.le)).1 1 hl2
    filter_upwards [h1, h2, Filter.eventually_gt_atTop (0 : ℝ)] with lamL hlt1 hgt2 hlam πHat hπh heq
    have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
    have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
    have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
      laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
    have hDmono : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        mixedRDI M (laplace T) (mean T) lamL lamG a < mixedRDI M (laplace T) (mean T) lamL lamG b := by
      intro a b ha hab hb
      have hDs : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (B * Ef (U (laplace T) lamL) m z)) :=
        fun z hz => Summable.of_nonneg_of_le
          (fun m => mul_nonneg (M.nonneg m) (mul_nonneg hB.le (Ef_nonneg hu hu1 hanti m hz.1)))
          (fun m => by
            have := mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hz.1 hz.2) hB.le
            have := mul_le_mul_of_nonneg_left this (M.nonneg m); linarith)
          (M.summable_succ.mul_left B)
      obtain ⟨m₀, _, hm₀⟩ := M.has_pos
      have hrow : ∀ z, mixedRDI M (laplace T) (mean T) lamL lamG z =
          ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m z) :=
        fun z => tsum_congr fun m => by rw [RDI_eq _ _ _ _ _ m]; rfl
      rw [hrow a, hrow b]
      exact (hDs a ⟨ha, hab.le.trans hb⟩).tsum_lt_tsum (i := m₀)
        (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ef_strictMono hu hu1 hanti m ha hab).le hB.le) (M.nonneg m))
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Ef_strictMono hu hu1 hanti m₀ ha hab) hB) hm₀)
        (hDs b ⟨ha.trans hab.le, hb⟩)
    constructor
    · by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
      · have := hDmono πHat x₁ hπh.1.le h (hx1π.trans hπmem.2).le; rw [heq] at this; linarith
      · rw [← h, heq] at hlt1; exact lt_irrefl 1 hlt1
    · by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
      · have := hDmono x₂ πHat (hπmem.1.trans hπx2).le h hπh.2.le; rw [heq] at this; linarith
      · rw [h, heq] at hgt2; exact lt_irrefl 1 hgt2
  have hS_ev_bracket : ∀ s₁ s₂ : ℝ, s₁ < infSurv M q πInf → infSurv M q πInf < s₂ →
      ∀ᶠ lamL in atTop, ∀ πHat : ℝ,
        πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
        s₁ < mixedSurv M (laplace T) lamL πHat ∧ mixedSurv M (laplace T) lamL πHat < s₂ := by
    intro s₁ s₂ hs1 hs2
    have hcont := hS_cont.continuousAt (Icc_mem_nhds hπmem.1 hπmem.2)
    have hnhd := hcont.eventually (Ioo_mem_nhds hs1 hs2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhd
    set x₁ := max (πInf / 2) (πInf - δ / 2)
    set x₂ := min ((πInf + 1) / 2) (πInf + δ / 2)
    have hx10 : 0 < x₁ := lt_of_lt_of_le (by linarith [hπmem.1]) (le_max_left _ _)
    have hx1π : x₁ < πInf := max_lt (by linarith [hπmem.1]) (by linarith)
    have hπx2 : πInf < x₂ := lt_min (by linarith [hπmem.2]) (by linarith)
    have hx21 : x₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hπmem.2])
    have hx1d : dist x₁ πInf < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : πInf - δ / 2 ≤ x₁ := le_max_right _ _
      linarith
    have hx2d : dist x₂ πInf < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : x₂ ≤ πInf + δ / 2 := min_le_right _ _
      linarith
    have hS1 := (tendsto_order.mp (tendsto_mixedSurv_atTop M T hx10.le (hx1π.trans hπmem.2).le)).1 s₁ (hball hx1d).1
    have hS2 := (tendsto_order.mp (tendsto_mixedSurv_atTop M T (hπmem.1.trans hπx2).le hx21.le)).2 s₂ (hball hx2d).2
    filter_upwards [hD_ev_bracket x₁ x₂ hx10 hx1π hπx2 hx21, hS1, hS2, Filter.eventually_gt_atTop (0 : ℝ)]
      with lamL hbr hlo hhi hlam πHat hπh heq
    obtain ⟨hL, hU⟩ := hbr πHat hπh heq
    have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
    have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
    have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
      laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
    have hSmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        mixedSurv M (laplace T) lamL a ≤ mixedSurv M (laplace T) lamL b := by
      intro a b ha hab hb
      have hPs : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * Pf (U (laplace T) lamL) m z) :=
        fun z hz => Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (Pf_nonneg hu hu1 hanti m hz.1))
          (fun m => by
            have := Pf_le_one hu hu1 hanti m hz.1 hz.2; have := M.nonneg m; nlinarith) M.summable_pmf
      have hrow : ∀ z, mixedSurv M (laplace T) lamL z = ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m z :=
        fun z => tsum_congr fun m => by rw [infectedFrac_eq _ _ _ m (laplace_zero T), sub_sub_cancel]; rfl
      rw [hrow a, hrow b]
      refine (hPs a ⟨ha, hab.trans hb⟩).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left ?_ (M.nonneg m))
        (hPs b ⟨ha.trans hab, hb⟩)
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _)
        (w_pos hu hu1 hanti (show j ≤ m by have := mem_range.mp hj; omega)).le
    exact ⟨lt_of_lt_of_le hlo (hSmono x₁ πHat hx10.le hL.le hπh.2.le),
      lt_of_le_of_lt (hSmono πHat x₂ hπh.1.le hU.le hx21.le) hhi⟩
  -- Helper for RU monotonicity at finite lamL
  have hRU_anti_fin : ∀ lamL > 0, ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 →
      mixedRU M (laplace T) (mean T) lamL lamG d < mixedRU M (laplace T) (mean T) lamL lamG c := by
    intro lamL hlam c d hc hcd hd
    have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
    have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
    have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
      laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
    have hVs : ∀ e ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun m : ℕ => M.pmf m * (B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m e j)) :=
      fun e he => Summable.of_nonneg_of_le
        (fun m => mul_nonneg (M.nonneg m) (mul_nonneg hB.le (vw_moment_nonneg hu hu1 hanti m he.1 he.2)))
        (fun m => by
          have := mul_le_mul_of_nonneg_left (vw_moment_le hu hu1 hanti m he.1 he.2) hB.le
          have := mul_le_mul_of_nonneg_left this (M.nonneg m); linarith)
        (M.summable_succ.mul_left B)
    obtain ⟨m₀, _, hm₀⟩ := M.has_pos
    have hrow : ∀ e, mixedRU M (laplace T) (mean T) lamL lamG e =
        ∑' m : ℕ, M.pmf m * (B * ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw (U (laplace T) lamL) m e j) :=
      fun e => tsum_congr fun m => by rw [RU_eq _ _ _ _ _ m]
    rw [hrow d, hrow c]
    exact (hVs d ⟨hc.trans hcd.le, hd⟩).tsum_lt_tsum (i := m₀)
      (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vac_strictAnti hu hu1 hanti m hc hcd hd).le hB.le) (M.nonneg m))
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (vac_strictAnti hu hu1 hanti m₀ hc hcd hd) hB) hm₀)
      (hVs c ⟨hc, hcd.le.trans hd⟩)
  refine ⟨hRstar_ev, πInf, hπmem, hπeq, ?_, ?_, ?_⟩
  · -- Case 1: infRU(1 - pInf) < 1 → eventually hC < h̃_D
    intro hlt
    have hc_cont : Continuous (infRU M q B) := by unfold infRU; fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc_cont.continuousAt.eventually (Iio_mem_nhds hlt))
    set c₀ := max (1 - infSurv M q πInf - δ / 2) 0
    have hc0_mem : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith [hpInf_pos]) zero_le_one⟩
    have hc0_lt : c₀ < 1 - infSurv M q πInf := max_lt (by linarith) (by linarith [hpInf_lt])
    have hc0_val : infRU M q B c₀ < 1 := hball (by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - infSurv M q πInf - δ / 2 ≤ c₀ := le_max_left _ _; linarith)
    have hVev := (tendsto_order.mp (hRU_ev c₀ hc0_mem)).2 1 hc0_val
    have hSev := hS_ev_bracket (infSurv M q πInf / 2) (1 - c₀) (by linarith [hpInf_pos]) (by linarith)
    filter_upwards [hVev, hSev, Filter.eventually_gt_atTop (0 : ℝ)] with lamL hVc0 hSbr hlam hC πHat hCh hCeq hπh hπeq'
    have ⟨_, hShi⟩ := hSbr πHat hπh hπeq'
    have hc0_lt_hD : c₀ < 1 - mixedSurv M (laplace T) lamL πHat := by linarith
    have hhC_lt_c0 : hC < c₀ := by
      by_contra hcon; rcases (not_lt.mp hcon).lt_or_eq with h | h
      · have := hRU_anti_fin lamL hlam c₀ hC hc0_mem.1 h hCh.2.le; rw [hCeq] at this; linarith
      · rw [h, hCeq] at hVc0; exact lt_irrefl 1 hVc0
    linarith
  · -- Case 2: 1 < infRU(1 - pInf) → eventually h̃_D < hC
    intro hgt
    have hc_cont : Continuous (infRU M q B) := by unfold infRU; fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc_cont.continuousAt.eventually (Ioi_mem_nhds hgt))
    set c₀ := min (1 - infSurv M q πInf + δ / 2) 1
    have hc0_mem : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (by linarith [hpInf_lt]) zero_le_one, min_le_right _ _⟩
    have hc0_gt : 1 - infSurv M q πInf < c₀ := lt_min (by linarith) (by linarith [hpInf_pos])
    have hc0_val : 1 < infRU M q B c₀ := hball (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : c₀ ≤ 1 - infSurv M q πInf + δ / 2 := min_le_left _ _; linarith)
    have hVev := (tendsto_order.mp (hRU_ev c₀ hc0_mem)).1 1 hc0_val
    have hSev := hS_ev_bracket (1 - c₀) ((1 + infSurv M q πInf) / 2) (by linarith) (by linarith [hpInf_lt])
    filter_upwards [hVev, hSev, Filter.eventually_gt_atTop (0 : ℝ)] with lamL hVc0 hSbr hlam hC πHat hCh hCeq hπh hπeq'
    have ⟨hSlo, _⟩ := hSbr πHat hπh hπeq'
    have hhD_lt_c0 : 1 - mixedSurv M (laplace T) lamL πHat < c₀ := by linarith
    have hc0_lt_hC : c₀ < hC := by
      by_contra hcon; rcases (not_lt.mp hcon).lt_or_eq with h | h
      · have := hRU_anti_fin lamL hlam hC c₀ hCh.1.le h hc0_mem.2; rw [hCeq] at this; linarith
      · rw [← h, hCeq] at hVc0; exact lt_irrefl 1 hVc0
    linarith
  · -- Case 3: infRU(1 - pInf) = 1 → h̃_D - hC → 0
    intro heq ε hε
    set cInf := 1 - infSurv M q πInf
    have hcInf_mem : cInf ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hpInf_lt], by linarith [hpInf_pos]⟩
    set c₁ := max (cInf - ε / 2) 0
    set c₂ := min (cInf + ε / 2) 1
    have hc1_lt : c₁ < cInf := max_lt (by linarith) hcInf_mem.1
    have hc2_gt : cInf < c₂ := lt_min (by linarith) hcInf_mem.2
    have hc1_mem : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hc1_lt.le.trans hcInf_mem.2.le⟩
    have hc2_mem : c₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hcInf_mem.1.le.trans hc2_gt.le, min_le_right _ _⟩
    have hv1 : 1 < infRU M q B c₁ := by rw [← heq]; exact infRU_strictAnti M hq1 hB hc1_mem.1 hc1_lt hcInf_mem.2.le
    have hv2 : infRU M q B c₂ < 1 := by rw [← heq]; exact infRU_strictAnti M hq1 hB hcInf_mem.1.le hc2_gt hc2_mem.2
    have hV1 := (tendsto_order.mp (hRU_ev c₁ hc1_mem)).1 1 hv1
    have hV2 := (tendsto_order.mp (hRU_ev c₂ hc2_mem)).2 1 hv2
    have hSev := hS_ev_bracket (1 - c₂) (1 - c₁) (by linarith) (by linarith)
    filter_upwards [hV1, hV2, hSev, Filter.eventually_gt_atTop (0 : ℝ)]
      with lamL hgt1 hlt2 hSbr hlam hC πHat hCh hCeq hπh hπeq'
    have ⟨hSlo, hShi⟩ := hSbr πHat hπh hπeq'
    have hhC1 : c₁ < hC := by
      by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
      · have := hRU_anti_fin lamL hlam hC c₁ hCh.1.le h hc1_mem.2; rw [hCeq] at this; linarith
      · rw [← h, hCeq] at hgt1; exact lt_irrefl 1 hgt1
    have hhC2 : hC < c₂ := by
      by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
      · have := hRU_anti_fin lamL hlam c₂ hC hc2_mem.1 h hCh.2.le; rw [hCeq] at this; linarith
      · rw [h, hCeq] at hlt2; exact lt_irrefl 1 hlt2
    have hc1_d : c₁ < 1 - mixedSurv M (laplace T) lamL πHat := by linarith
    have hc2_d : 1 - mixedSurv M (laplace T) lamL πHat < c₂ := by linarith
    have h1 : cInf - ε / 2 ≤ c₁ := le_max_left _ _
    have h2 : c₂ ≤ cInf + ε / 2 := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith

/-- Closed form of `meanM (negbinLaw r b) = r * b`. -/
lemma negbin_meanM {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    meanM (negbinLaw r b hr hb) = r * b := by
  unfold meanM
  have h1 : 0 < 1 + b := by linarith
  have hy : |b / (1 + b)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
  have hs := (negbinLaw r b hr hb).summable_mean
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, zero_add]
  dsimp only [negbinLaw]
  have heq : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ((1 + b) ^ (-r) * (pochR r (m + 1) * (b / (1 + b)) ^ (m + 1)))) =
      fun m : ℕ => (1 + b) ^ (-r) * (r * (b / (1 + b))) * (pochR (r + 1) m * (b / (1 + b)) ^ m) := by
    ext m
    have hp : pochR r (m + 1) * ((m : ℝ) + 1) = r * pochR (r + 1) m := by
      have h := pochR_add r 1 m
      have hc : ((m + 1).choose 1 : ℝ) = (m : ℝ) + 1 := by simp [Nat.choose_one_right]
      have hp1 : pochR r 1 = r := by simp [pochR]
      rw [hc, hp1] at h; exact_mod_cast h
    rw [pow_succ]; push_cast
    linear_combination ((1 + b) ^ (-r) * (b / (1 + b)) ^ m * (b / (1 + b))) * hp
  rw [heq, tsum_mul_left, (hasSum_pochR (r := r + 1) hy).tsum_eq]
  have e : 1 - b / (1 + b) = (1 + b)⁻¹ := by field_simp; ring
  rw [e, Real.inv_rpow h1.le, ← Real.rpow_neg h1.le, neg_neg]
  have hpow : (1 + b) ^ (-r) * (1 + b) ^ (r + 1) = 1 + b := by
    rw [← Real.rpow_add h1]; norm_num
  calc (1 + b) ^ (-r) * (r * (b / (1 + b))) * (1 + b) ^ (r + 1)
      = r * b / (1 + b) * ((1 + b) ^ (-r) * (1 + b) ^ (r + 1)) := by ring
    _ = r * b / (1 + b) * (1 + b) := by rw [hpow]
    _ = r * b := by field_simp

lemma negbin_thinnedPGF {r b q x : ℝ} (hr : 0 < r) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    thinnedPGF (negbinLaw r b hr hb) q x = (1 + b * (1 - q) * (1 - x)) ^ (-r) := by
  unfold thinnedPGF negbinLaw
  have h1 : 0 < 1 + b := by linarith
  set z := q + (1 - q) * x
  have hz0 : 0 ≤ z := by nlinarith
  have hz1 : z ≤ 1 := by nlinarith
  have hy : |b * z / (1 + b)| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one h1]; nlinarith
  have heq : (fun m : ℕ => (1 + b) ^ (-r) * (pochR r m * (b / (1 + b)) ^ m) * z ^ m) =
      fun m : ℕ => (1 + b) ^ (-r) * (pochR r m * (b * z / (1 + b)) ^ m) := by
    ext m; rw [div_pow, div_pow, mul_pow]; ring
  rw [heq, tsum_mul_left, (hasSum_pochR (r := r) hy).tsum_eq]
  have he : 1 - b * z / (1 + b) = (1 + b * (1 - q) * (1 - x)) / (1 + b) := by
    dsimp [z]; field_simp; ring
  have hnum : 0 < 1 + b * (1 - q) * (1 - x) := by nlinarith
  rw [he, Real.div_rpow hnum.le h1.le, Real.rpow_neg h1.le r, div_inv_eq_mul]
  have hpos : (1 + b) ^ r ≠ 0 := (Real.rpow_pos_of_pos h1 r).ne'
  field_simp

lemma negbin_thinnedPGFDerivRaw {r b q x : ℝ} (hr : 0 < r) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    thinnedPGFDerivRaw (negbinLaw r b hr hb) q x = r * b * (1 + b * (1 - q) * (1 - x)) ^ (-(r + 1)) := by
  unfold thinnedPGFDerivRaw negbinLaw
  have h1 : 0 < 1 + b := by linarith
  set z := q + (1 - q) * x
  have hz0 : 0 ≤ z := by nlinarith
  have hz1 : z ≤ 1 := by nlinarith
  have hy : |b * z / (1 + b)| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one h1]; nlinarith
  have hs : Summable (fun m : ℕ => (1 + b) ^ (-r) * (pochR r m * (b / (1 + b)) ^ m) * (m : ℝ) * z ^ (m - 1)) :=
    Summable.of_nonneg_of_le (fun m => by
      have := pochR_pos hr m; have := Real.rpow_nonneg h1.le (-r); positivity)
      (fun m => by
        have hle : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0 hz1
        have h2 : 0 ≤ (1 + b) ^ (-r) * (pochR r m * (b / (1 + b)) ^ m) * (m : ℝ) := by
          have := pochR_pos hr m; have := Real.rpow_nonneg h1.le (-r); positivity
        exact mul_le_of_le_one_right h2 hle) ((negbinLaw r b hr hb).summable_mean.congr fun m => by dsimp [negbinLaw]; ring)
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  have heq : (fun m : ℕ => (1 + b) ^ (-r) * (pochR r (m + 1) * (b / (1 + b)) ^ (m + 1)) *
      ((m + 1 : ℕ) : ℝ) * z ^ (m + 1 - 1)) =
      fun m : ℕ => (1 + b) ^ (-r) * (r * (b / (1 + b))) * (pochR (r + 1) m * (b * z / (1 + b)) ^ m) := by
    ext m
    have hp : pochR r (m + 1) * ((m : ℝ) + 1) = r * pochR (r + 1) m := by
      have h := pochR_add r 1 m
      have hc : ((m + 1).choose 1 : ℝ) = (m : ℝ) + 1 := by simp [Nat.choose_one_right]
      have hp1 : pochR r 1 = r := by simp [pochR]
      rw [hc, hp1] at h; exact_mod_cast h
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, div_pow (b * z), mul_pow b z, div_pow b (1 + b)]
    push_cast
    linear_combination ((1 + b) ^ (-r) * (b ^ m * z ^ m / (1 + b) ^ m) * (b / (1 + b))) * hp
  rw [heq, tsum_mul_left, (hasSum_pochR (r := r + 1) hy).tsum_eq]
  have he : 1 - b * z / (1 + b) = (1 + b * (1 - q) * (1 - x)) / (1 + b) := by
    dsimp [z]; field_simp; ring
  have hnum : 0 < 1 + b * (1 - q) * (1 - x) := by nlinarith
  rw [he, Real.div_rpow hnum.le h1.le, Real.rpow_neg h1.le (r + 1), div_inv_eq_mul]
  have hpow : (1 + b) ^ (-r) * (1 + b) ^ (r + 1) = 1 + b := by
    rw [← Real.rpow_add h1]; norm_num
  calc (1 + b) ^ (-r) * (r * (b / (1 + b))) * ((1 + b * (1 - q) * (1 - x)) ^ (-(r + 1)) * (1 + b) ^ (r + 1))
      = r * b * (1 + b * (1 - q) * (1 - x)) ^ (-(r + 1)) / (1 + b) * ((1 + b) ^ (-r) * (1 + b) ^ (r + 1)) := by ring
    _ = r * b * (1 + b * (1 - q) * (1 - x)) ^ (-(r + 1)) / (1 + b) * (1 + b) := by rw [hpow]
    _ = r * b * (1 + b * (1 - q) * (1 - x)) ^ (-(r + 1)) := by field_simp

/-- **Theorem (Negative Binomial `r > 1`, large `λ_L`)**: for EVERY `r > 1`, `b > 0`,
`T : InfectiousPeriod` (even when `P(T_I = 0) > 0`!), and `lamG > 0` with
`lamG * mean T * (1 + (1 - P(T_I = 0)) * r * b) > 1`, `h_C(λ_L) < h̃_D(λ_L)` for all
sufficiently large `λ_L`. -/
theorem large_lamL_negbin_gt {r b : ℝ} (hr : 1 < r) (hb : 0 < b) (T : InfectiousPeriod)
    {lamG : ℝ} (hg : 0 < lamG)
    (hRinf : 1 < lamG * mean T * (1 + (1 - zeroMass T) * r * b)) :
    let M := negbinLaw r b (by linarith) hb
    ∀ᶠ lamL in atTop, MixedHerdGt M (laplace T) (mean T) lamL lamG := by
  intro M
  have hr0 : 0 < r := by linarith
  have hm := negbin_meanM hr0 hb
  have hR' : 1 < lamG * mean T * (1 + (1 - zeroMass T) * meanM M) := by
    rw [hm]; simpa [mul_assoc] using hRinf
  obtain ⟨hRstar_ev, πInf, hπmem, hπeq, hgt_case, _, _⟩ := large_lamL_limit_criterion M T hg hR'
  have hq0 := zeroMass_nonneg T
  have hq1 := zeroMass_lt_one T
  set q := zeroMass T
  set B := lamG * mean T
  have hB : 0 < B := mul_pos hg T.mean_pos
  set b' := b * (1 - q)
  have hb' : 0 < b' := mul_pos hb (by linarith)
  set D := 1 + b' * (1 - πInf)
  have hDgt : 1 < D := by dsimp [D]; nlinarith [hπmem.2]
  have hF : thinnedPGF M q πInf = D ^ (-r) := negbin_thinnedPGF hr0 hb hq0 hq1 hπmem.1.le hπmem.2.le
  have hF' : thinnedPGFDerivRaw M q πInf = r * b * D ^ (-(r + 1)) :=
    negbin_thinnedPGFDerivRaw hr0 hb hq0 hq1 hπmem.1.le hπmem.2.le
  have hRU_lt : infRU M q B (1 - infSurv M q πInf) < 1 := by
    have hcmp : infRU M q B (1 - infSurv M q πInf) < infRDI M q B πInf := by
      unfold infRU infRDI infSurv
      rw [hm, hF, hF', show (1 - (1 - πInf * D ^ (-r))) = πInf * D ^ (-r) by ring]
      have hDpos : 0 < D := by linarith
      have hDr_gt : D < D ^ r := by
        have := Real.rpow_lt_rpow_of_exponent_lt hDgt hr; simpa using this
      have hsplit : D ^ (-(r + 1)) = D ^ (-r) * D⁻¹ := by
        rw [← Real.rpow_neg_one D, ← Real.rpow_add hDpos]; congr 1; ring
      have hinv_lt : D ^ (-r) < D⁻¹ := by
        rw [Real.rpow_neg hDpos.le]; exact inv_strictAnti₀ hDpos hDr_gt
      have hlhs : B * (πInf * D ^ (-r)) * (1 + πInf * D ^ (-r) * (1 - q) * (r * b)) =
          B * (πInf * D ^ (-r) + (1 - q) * πInf ^ 2 * r * b * (D ^ (-r) * D ^ (-r))) := by ring
      have hrhs : B * (πInf * D ^ (-r) + (1 - q) * πInf ^ 2 * (r * b * D ^ (-(r + 1)))) =
          B * (πInf * D ^ (-r) + (1 - q) * πInf ^ 2 * r * b * (D ^ (-r) * D⁻¹)) := by rw [hsplit]; ring
      rw [hlhs, hrhs]
      have hpos : 0 < B * ((1 - q) * πInf ^ 2 * r * b * D ^ (-r)) := by
        have := Real.rpow_pos_of_pos hDpos (-r); have := hπmem.1; positivity
      nlinarith
    exact hcmp.trans_eq hπeq
  filter_upwards [hRstar_ev, hgt_case hRU_lt, Filter.eventually_gt_atTop (0 : ℝ)] with lamL hRs hcmp hlam
  have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
  have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlam
  have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
    laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlam.le)
  obtain ⟨hC, κHat, πHat, hChyp, hKhyp, _, _, hzmem, _, _⟩ :=
    mixed_exists_unique M (laplace_zero T) hu hu1 hanti hB hRs
  exact ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem,
    hcmp hC πHat hChyp.1 hChyp.2.1 hKhyp.2.1 hKhyp.2.2.2.2.1⟩

/-- **Corollary (Boundary `r = 1`, logarithmic household sizes)**: for every finite `λ_L > 0`,
`h̃_D(λ_L) < h_C(λ_L)` strictly (`logarithmic_hd_lt_hc`), while as `λ_L → ∞` the gap
`h̃_D(λ_L) - h_C(λ_L) → 0` (recovering Ball et al. Theorem 4.3 at `P(T_I = 0) = 0`). -/
theorem negbin_one_limit_eq {b : ℝ} (hb : 0 < b) (T : InfectiousPeriod)
    {lamG : ℝ} (hg : 0 < lamG)
    (hRinf : 1 < lamG * mean T * (1 + (1 - zeroMass T) * b)) :
    let M := negbinLaw 1 b one_pos hb
    (∀ lamL > 0, 1 < mixedRstar M (laplace T) (mean T) lamL lamG →
      MixedHerdLt M (laplace T) (mean T) lamL lamG) ∧
    (∀ ε > 0, ∀ᶠ lamL in atTop, ∀ hC πHat : ℝ,
      hC ∈ Set.Ioo (0 : ℝ) 1 → mixedRU M (laplace T) (mean T) lamL lamG hC = 1 →
      πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
      |(1 - mixedSurv M (laplace T) lamL πHat) - hC| < ε) := by
  intro M
  refine ⟨fun lamL hl hR => logarithmic_hd_lt_hc hb T hl hg hR, ?_⟩
  have hm : meanM M = b := by simpa using negbin_meanM one_pos hb
  have hR' : 1 < lamG * mean T * (1 + (1 - zeroMass T) * meanM M) := by
    rw [hm]; simpa [mul_assoc] using hRinf
  obtain ⟨_, πInf, hπmem, hπeq, _, _, heq_case⟩ := large_lamL_limit_criterion M T hg hR'
  apply heq_case
  have hq0 := zeroMass_nonneg T
  have hq1 := zeroMass_lt_one T
  set q := zeroMass T
  set D := 1 + b * (1 - q) * (1 - πInf)
  have hDpos : 0 < D := by
    have hnn : 0 ≤ b * (1 - q) * (1 - πInf) := mul_nonneg (mul_nonneg hb.le (by linarith)) (by linarith [hπmem.2])
    dsimp [D]; linarith
  have hF : thinnedPGF M q πInf = D ^ (-(1 : ℝ)) := negbin_thinnedPGF one_pos hb hq0 hq1 hπmem.1.le hπmem.2.le
  have hF' : thinnedPGFDerivRaw M q πInf = 1 * b * D ^ (-((1 : ℝ) + 1)) :=
    negbin_thinnedPGFDerivRaw one_pos hb hq0 hq1 hπmem.1.le hπmem.2.le
  have hcmp : infRU M q (lamG * mean T) (1 - infSurv M q πInf) = infRDI M q (lamG * mean T) πInf := by
    unfold infRU infRDI infSurv
    rw [hm, hF, hF', show (1 - (1 - πInf * D ^ (-(1 : ℝ)))) = πInf * D ^ (-(1 : ℝ)) by ring,
      Real.rpow_neg_one, show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num,
      show D ^ (-2 : ℝ) = (D⁻¹) ^ 2 by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hDpos.le, Real.rpow_natCast, inv_pow]]
    ring
  exact hcmp.trans hπeq

/-!
### Section 7: Universal small-`λ_L` dispersion dichotomy & complete NegBin `r > 1` phase transition

For any `HousemateLaw` `M` with finite third moment (`Summable (fun m => (m : ℝ)^3 * M.pmf m)`),
any `T : InfectiousPeriod` (no second moment required), and any `λ_G > 0` with
`B = λ_G * E[T_I] > 1`, the proof of `small_lamL_dispersion_dichotomy` establishes the
internal residual limit
`((1 - mixedRU M (laplace T) (mean T) λ_L λ_G (1 - pF λ_L)) / λ_L^2) → 2 * (E[T_I])^2 * B⁻¹ * (1 - B⁻¹) * (E[M] - Var(M))`
as `λ_L → 0⁺` (the theorem statement exposes the resulting sign dichotomy; `mixedRU_diff_bounds`
is also proved above as a helper lemma):

- If `Var(M) > E[M]`, then `MixedHerdLt` (`h̃_D(λ_L) < h_C(λ_L)`) for all sufficiently small `λ_L > 0`.
- If `Var(M) < E[M]`, then `MixedHerdGt` (`h_C(λ_L) < h̃_D(λ_L)`) for all sufficiently small `λ_L > 0`.

Combining Sections 6 and 7 yields `negbin_gt_one_phase_transition`:
for every `r > 1`, `b > 0`, `T : InfectiousPeriod`, and `λ_G > 0` with `λ_G * E[T_I] > 1`:
- `MixedHerdLt` (`h̃_D(λ_L) < h_C(λ_L)`) for all sufficiently small `λ_L > 0`, AND
- `MixedHerdGt` (`h_C(λ_L) < h̃_D(λ_L)`) for all sufficiently large `λ_L`.
-/

lemma one_sub_exp_mul_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-((k : ℝ) * x)) ≤ (k : ℝ) * (1 - Real.exp (-x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : -(((k + 1 : ℕ) : ℝ) * x) = -((k : ℝ) * x) + -x := by push_cast; ring
    rw [he, Real.exp_add]
    have h1 : Real.exp (-((k : ℝ) * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : 0 ≤ 1 - Real.exp (-x) := by linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
    push_cast; nlinarith

lemma one_sub_laplace_mul_le (T : InfectiousPeriod) (k : ℕ) {lamL : ℝ} (hl : 0 ≤ lamL) :
    1 - laplace T ((k : ℝ) * lamL) ≤ (k : ℝ) * (1 - laplace T lamL) := by
  have := T.isProb
  have h1 : 1 - laplace T ((k : ℝ) * lamL) = ∫ t, (1 - Real.exp (-((k : ℝ) * lamL * t))) ∂T.law := by
    rw [integral_sub (integrable_const 1) (laplace_integrable T (by positivity)), integral_const]
    simp [laplace]
  have h2 : 1 - laplace T lamL = ∫ t, (1 - Real.exp (-(lamL * t))) ∂T.law := by
    rw [integral_sub (integrable_const 1) (laplace_integrable T hl), integral_const]
    simp [laplace]
  rw [h1, h2, ← integral_const_mul]
  refine integral_mono_ae ((integrable_const 1).sub (laplace_integrable T (by positivity)))
    (((integrable_const 1).sub (laplace_integrable T hl)).const_mul _) ?_
  filter_upwards [T.nonneg] with t ht
  have := one_sub_exp_mul_le k (mul_nonneg hl ht)
  simpa [mul_assoc] using this

lemma one_sub_laplace_le_mul_mean (T : InfectiousPeriod) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - laplace T θ ≤ θ * mean T := by
  have := T.isProb
  have h1 : 1 - laplace T θ = ∫ t, (1 - Real.exp (-(θ * t))) ∂T.law := by
    rw [integral_sub (integrable_const 1) (laplace_integrable T hθ), integral_const]
    simp [laplace]
  rw [h1, mean, ← integral_const_mul]
  refine integral_mono_ae ((integrable_const 1).sub (laplace_integrable T hθ))
    (T.integrable_id.const_mul θ) ?_
  filter_upwards [T.nonneg] with t ht
  linarith [Real.add_one_le_exp (-(θ * t))]

/-- `(1 - laplace T (k * lamL)) / lamL → k * mean T` as `lamL → 0⁺` (no second moment needed). -/
lemma tendsto_one_sub_laplace_div (T : InfectiousPeriod) (k : ℕ) :
    Tendsto (fun lamL : ℝ => (1 - laplace T ((k : ℝ) * lamL)) / lamL)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k : ℝ) * mean T)) := by
  have := T.isProb
  let F : ℝ → ℝ → ℝ := fun lamL t => (1 - Real.exp (-((k : ℝ) * lamL * t))) / lamL
  have heq : ∀ lamL > 0, (1 - laplace T ((k : ℝ) * lamL)) / lamL = ∫ t, F lamL t ∂T.law := by
    intro lamL hlp
    rw [show ∫ t, F lamL t ∂T.law = (∫ t, (1 - Real.exp (-((k : ℝ) * lamL * t))) ∂T.law) / lamL by
      exact integral_div _ _]
    congr 1
    have h : 0 ≤ (k : ℝ) * lamL := mul_nonneg (Nat.cast_nonneg k) hlp.le
    rw [integral_sub (integrable_const 1) (laplace_integrable T h), integral_const]
    simp [laplace]
  have hdom : Tendsto (fun lamL : ℝ => ∫ t, F lamL t ∂T.law) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t, (k : ℝ) * t ∂T.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun t => (k : ℝ) * t) ?_ ?_
      (T.integrable_id.const_mul (k : ℝ)) ?_
    · filter_upwards [self_mem_nhdsWithin] with lamL _
      exact (by fun_prop : Continuous (F lamL)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with lamL hlam
      have hlp : 0 < lamL := hlam
      filter_upwards [T.nonneg] with t ht
      have hnn : 0 ≤ 1 - Real.exp (-((k : ℝ) * lamL * t)) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hlp.le) ht))]
      rw [Real.norm_of_nonneg (div_nonneg hnn hlp.le), div_le_iff₀ hlp]
      linarith [Real.add_one_le_exp (-((k : ℝ) * lamL * t))]
    · filter_upwards [T.nonneg] with t _
      have hd : HasDerivAt (fun lamL : ℝ => 1 - Real.exp (-((k : ℝ) * lamL * t))) ((k : ℝ) * t) 0 := by
        have h1 : HasDerivAt (fun lamL : ℝ => -((k : ℝ) * lamL * t)) (-((k : ℝ) * t)) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)).mul_const t |>.neg
          exact this.congr_deriv (by ring)
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h1.exp)).congr_deriv (by simp)
      have hslope := hd.tendsto_slope_zero_right
      refine hslope.congr fun lamL => ?_
      simp [F, smul_eq_mul, div_eq_inv_mul]
  rw [integral_const_mul] at hdom
  exact hdom.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (heq lamL hlam).symm)

/-- Inductive upper bound `G u j 1 ≤ j! * ∏_{i < j} (1 - u i)` for antitone `u` with `u i ≤ 1`. -/
lemma G_le_factorial_prod (j : ℕ) : ∀ (u : ℕ → ℝ), Antitone u → (∀ i, u i ≤ 1) →
    G u j 1 ≤ (j.factorial : ℝ) * ∏ i ∈ range j, (1 - u i) := by
  induction j with
  | zero => intro u _ _; simp [G_zero]
  | succ j ih =>
    intro u hu hle1
    have hshift : ∀ y ∈ Set.Icc (u 0) 1, G (sh u) j y ≤ G (sh u) j 1 := by
      intro y hy
      have hmono : MonotoneOn (G (sh u) j) (Set.Ici (u 0)) := by
        cases j with
        | zero => intro a _ b _ _; simp [G_zero]
        | succ k =>
          refine monotoneOn_of_deriv_nonneg (convex_Ici _) (G_continuous _ _).continuousOn
            (fun z _ => (G_hasDeriv k (sh u) z).differentiableAt.differentiableWithinAt) ?_
          intro z hz
          rw [interior_Ici, Set.mem_Ioi] at hz
          rw [(G_hasDeriv k (sh u) z).deriv]
          have hnn := G_nonneg k (sh (sh u)) (sh_antitone (sh_antitone hu)) z
            (le_trans (hu (show 0 ≤ 2 by omega)) hz.le)
          positivity
      exact hmono (Set.mem_Ici.mpr hy.1) (Set.mem_Ici.mpr (hle1 0)) hy.2
    have hmvt : G u (j + 1) 1 - G u (j + 1) (u 0) ≤
        ((j : ℝ) + 1) * G (sh u) j 1 * (1 - u 0) := by
      have hle_mvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (u 0) 1)
        (G_continuous u (j + 1)).continuousOn
        (fun z _ => (G_hasDeriv j u z).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [(G_hasDeriv j u z).deriv]
          exact mul_le_mul_of_nonneg_left (hshift z (interior_subset hz)) (by positivity))
        (u 0) (Set.left_mem_Icc.mpr (hle1 0)) 1 (Set.right_mem_Icc.mpr (hle1 0)) (hle1 0)
      exact hle_mvt
    rw [G_at_start, sub_zero] at hmvt
    have hih := ih (sh u) (sh_antitone hu) (fun i => hle1 (i + 1))
    have hprod : ∏ i ∈ range (j + 1), (1 - u i) = (1 - u 0) * ∏ i ∈ range j, (1 - sh u i) := by
      rw [prod_range_succ', mul_comm]; rfl
    rw [hprod, Nat.factorial_succ]; push_cast
    have h1u0 : 0 ≤ 1 - u 0 := by linarith [hle1 0]
    calc G u (j + 1) 1 ≤ ((j : ℝ) + 1) * G (sh u) j 1 * (1 - u 0) := hmvt
      _ ≤ ((j : ℝ) + 1) * (↑j.factorial * ∏ i ∈ range j, (1 - sh u i)) * (1 - u 0) := by gcongr
      _ = ((j : ℝ) + 1) * ↑j.factorial * ((1 - u 0) * ∏ i ∈ range j, (1 - sh u i)) := by ring

lemma one_sub_pow_sub_mul_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ^ m - (m : ℝ) * (1 - x) * x ^ (m - 1) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * (1 - x) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hpow : x ^ (m + 1 + 1) = x ^ (m + 1) * x := pow_succ x (m + 1)
      have hstep : 1 - x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * (1 - x) * x ^ (m + 1) -
          (1 - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (1 - x) * x ^ m) =
          ((m + 1 : ℕ) : ℝ) * (1 - x) ^ 2 * x ^ m := by
        rw [show m + 2 = m + 1 + 1 by omega, pow_succ x (m + 1), pow_succ x m]; push_cast; ring
      have hxpow : x ^ m ≤ 1 := pow_le_one₀ hx hx1
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 - x) ^ 2 := by positivity
      have hdiff : ((m + 1 : ℕ) : ℝ) * (1 - x) ^ 2 * x ^ m ≤ ((m + 1 : ℕ) : ℝ) * (1 - x) ^ 2 := by nlinarith
      push_cast at ih hstep hdiff ⊢
      linarith

lemma pow_sub_pow_le_mul_sub (m : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx1 : x ≤ 1) :
    x ^ m - y ^ m ≤ (m : ℝ) * (x - y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]; push_cast
    have h1 : y ^ m ≤ 1 := pow_le_one₀ hy (hxy.trans hx1)
    have h2 : x ^ m * x - y ^ m * y = (x ^ m - y ^ m) * x + y ^ m * (x - y) := by ring
    rw [h2]
    have h3 : (x ^ m - y ^ m) * x ≤ (m : ℝ) * (x - y) * 1 :=
      mul_le_mul ih hx1 (by linarith [pow_le_pow_left₀ hy hxy m]) (by positivity)
    have h4 : y ^ m * (x - y) ≤ 1 * (x - y) := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith

lemma tail_w_le {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) (hv1 : v 0 < 1) (hanti : Antitone v)
    {ε : ℝ} (hε0 : 1 - v 0 ≤ ε) (hε1 : v 0 - v 1 ≤ ε) (m : ℕ) :
    ∑ j ∈ Ico 2 (m + 1), w v m j ≤ (3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * ε ^ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have hsplit : ∑ j ∈ range (m + 2), w v (m + 1) j =
        w v (m + 1) 0 + w v (m + 1) 1 + ∑ j ∈ Ico 2 (m + 2), w v (m + 1) j := by
      rw [sum_range_succ', sum_range_succ']
      have hico : ∑ j ∈ Ico 2 (m + 2), w v (m + 1) j = ∑ k ∈ range m, w v (m + 1) (k + 2) := by
        rw [sum_Ico_eq_sum_range]; exact sum_congr (by simp) fun k _ => by congr 1; omega
      rw [hico]; ring
    have hwsum := w_sum v (m + 1)
    have hw0 : w v (m + 1) 0 = v 0 ^ (m + 1) := by simp [w, G_zero]
    have hw1 : w v (m + 1) 1 = ((m + 1 : ℕ) : ℝ) * (1 - v 0) * v 1 ^ m := by
      rw [w, G_eq]; simp [G_zero, Nat.choose_one_right]; ring
    have hsub : ∑ j ∈ Ico 2 (m + 2), w v (m + 1) j =
        (1 - v 0 ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (1 - v 0) * v 0 ^ m) +
        ((m + 1 : ℕ) : ℝ) * (1 - v 0) * (v 0 ^ m - v 1 ^ m) := by
      linarith
    rw [hsub]
    have h1 := one_sub_pow_sub_mul_le (m + 1) (hv 0).le hv1.le
    have h2 := pow_sub_pow_le_mul_sub m (hv 1).le (hanti (Nat.zero_le 1)) hv1.le
    have hεnn : 0 ≤ ε := le_trans (by linarith [hv1]) hε0
    have h1v0 : 0 ≤ 1 - v 0 := by linarith [hv1]
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have ht1 : 1 - v 0 ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * (1 - v 0) * v 0 ^ m ≤
        ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * ε ^ 2 := by
      calc _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * (1 - v 0) ^ 2 := h1
        _ = ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * (1 - v 0) ^ 2 := by push_cast; ring
        _ ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) / 2 * ε ^ 2 := by
            gcongr
    have ht2 : ((m + 1 : ℕ) : ℝ) * (1 - v 0) * (v 0 ^ m - v 1 ^ m) ≤
        ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ε ^ 2 := by
      calc _ ≤ ((m + 1 : ℕ) : ℝ) * (1 - v 0) * ((m : ℝ) * (v 0 - v 1)) := by
            gcongr
        _ = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((1 - v 0) * (v 0 - v 1)) := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) * (ε * ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hε0 (by linarith [hε1, hanti (Nat.zero_le 1)])
                (by linarith [hanti (Nat.zero_le 1)]) hεnn) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ε ^ 2 := by ring
    push_cast at ht1 ht2 ⊢; linarith

lemma G_one_eq (u : ℕ → ℝ) : G u 1 1 = 1 - u 0 := by
  rw [G_eq]; simp [G_zero]

lemma G_two_eq (u : ℕ → ℝ) : G u 2 1 = (1 - u 0) * (1 + u 0 - 2 * u 1) := by
  rw [G_eq, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, G_zero, mul_one,
    Nat.choose_one_right, G_one_eq]; norm_num; ring

lemma small_lamL_Rstar_gt (M : HousemateLaw) (T : InfectiousPeriod) {lamL lamG : ℝ}
    (hl : 0 < lamL) (hg : 0 < lamG) (hB : 1 < lamG * mean T) :
    1 < mixedRstar M (laplace T) (mean T) lamL lamG := by
  have _ := hg
  set u := U (laplace T) lamL
  set B := lamG * mean T
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hl.le)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T hl
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hl.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hmu_ge : ∀ m : ℕ, 1 ≤ mu (laplace T) lamL (m + 1) := fun m => by
    rw [mu_succ]
    have hS := S_le u hanti (fun i => (hu i).le) m 1 hu1.le
    rw [one_pow, mul_one] at hS
    change (1 : ℝ) ≤ (m : ℝ) + 1 - S u m 1
    linarith
  have hBpos : 0 ≤ B := (one_pos.trans hB).le
  have hRs : Summable (fun m : ℕ => M.pmf m * Rstar (m + 1) (laplace T) (mean T) lamL lamG) := by
    have hdom : Summable (fun m : ℕ => M.pmf m * ((m : ℝ) + 1) * B) := M.summable_succ.mul_right B
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (by
        change 0 ≤ mu (laplace T) lamL (m + 1) * lamG * mean T
        rw [mul_assoc]
        exact mul_nonneg (by linarith [hmu_ge m]) hBpos))
      (fun m => by
        have hmu_le : mu (laplace T) lamL (m + 1) ≤ (m : ℝ) + 1 := by
          rw [mu_succ, ← sum_succ_w]
          calc ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * w u m j
              ≤ ∑ j ∈ range (m + 1), ((m : ℝ) + 1) * w u m j :=
                sum_le_sum fun j hj =>
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ (mem_range.mp hj)) 1)
                    (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_range.mp hj))).le
            _ = (m : ℝ) + 1 := by rw [← mul_sum, w_sum, mul_one]
        have hRle : Rstar (m + 1) (laplace T) (mean T) lamL lamG ≤ ((m : ℝ) + 1) * B := by
          change mu (laplace T) lamL (m + 1) * lamG * mean T ≤ ((m : ℝ) + 1) * B
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hmu_le hBpos
        calc M.pmf m * Rstar (m + 1) (laplace T) (mean T) lamL lamG
            ≤ M.pmf m * (((m : ℝ) + 1) * B) := mul_le_mul_of_nonneg_left hRle (M.nonneg m)
          _ = M.pmf m * ((m : ℝ) + 1) * B := by ring)
      hdom
  calc (1 : ℝ) < B := hB
    _ = ∑' m : ℕ, M.pmf m * B := by rw [tsum_mul_right, M.sum_one, one_mul]
    _ ≤ mixedRstar M (laplace T) (mean T) lamL lamG :=
        (M.summable_pmf.mul_right B).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (by
          change B ≤ mu (laplace T) lamL (m + 1) * lamG * mean T
          rw [mul_assoc]
          exact le_mul_of_one_le_left hBpos (hmu_ge m)) (M.nonneg m)) hRs

/-- Upper bound `μ_{M+1} ≤ 1 + M^2 * (1 - u 0)` from the `i = 0` term of `S`. -/
lemma mu_succ_le_one_add {φ : ℝ → ℝ} {lamL : ℝ} (hu : ∀ j, 0 < U φ lamL j)
    (hu1 : U φ lamL 0 < 1) (hanti : Antitone (U φ lamL)) (M : ℕ) :
    mu φ lamL (M + 1) ≤ 1 + (M : ℝ) ^ 2 * (1 - U φ lamL 0) := by
  set u := U φ lamL
  rw [mu_succ]
  have hSge : (M : ℝ) * u 0 ^ M ≤ S u M 1 := by
    unfold S
    have h0 : (M : ℝ) * u 0 ^ M = ((M : ℝ) - (0 : ℕ)) * ((M.choose 0 : ℝ) * u 0 ^ (M - 0) * G u 0 1) := by
      simp [G_zero]
    rw [h0]
    refine single_le_sum (f := fun i : ℕ => ((M : ℝ) - (i : ℝ)) * ((M.choose i : ℝ) * u i ^ (M - i) * G u i 1))
      (fun i hi => ?_) (mem_range.mpr (Nat.succ_pos M))
    have hi' : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
    have hi_r : (i : ℝ) ≤ M := by exact_mod_cast hi'
    have h1 : (0 : ℝ) ≤ (M : ℝ) - (i : ℝ) := by linarith
    have h2 : 0 ≤ G u i 1 := (G_pos i u hanti 1 hu1).le
    have h3 : 0 ≤ u i := (hu i).le
    positivity
  have hbern : 1 - (M : ℝ) * (1 - u 0) ≤ u 0 ^ M := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - u 0) by linarith [hu 0]) M
    have he : 1 + -(1 - u 0) = u 0 := by ring
    rw [he] at h
    linarith
  have h1 : (M : ℝ) * (1 - (M : ℝ) * (1 - u 0)) ≤ (M : ℝ) * u 0 ^ M :=
    mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg M)
  linarith

/-- Derivative of the single-household vaccination threshold `RU (m + 1) ... c`. -/
lemma RU_hasDeriv (m : ℕ) (φ : ℝ → ℝ) (mT lamL lamG c : ℝ) :
    HasDerivAt (fun x => RU (m + 1) φ mT lamL lamG x)
      (-(lamG * mT * ∑ v ∈ range (m + 1), (m.choose v : ℝ) * c ^ v * (1 - c) ^ (m - v) *
        ((((m + 1 - v : ℕ) : ℝ) * mu φ lamL (m + 1 - v)) -
          (((m - v : ℕ) : ℝ) * mu φ lamL (m - v))))) c := by
  let h : ℕ → ℝ := fun k => (k : ℝ) * mu φ lamL k
  have hfun : (fun x => RU (m + 1) φ mT lamL lamG x) = fun x =>
      (lamG * mT / ((m : ℝ) + 1)) * ∑ v ∈ range (m + 2),
        ((m + 1).choose v : ℝ) * x ^ v * (1 - x) ^ (m + 1 - v) * h (m + 1 - v) := by
    ext x; unfold RU; rw [mul_sum]; refine sum_congr rfl fun v _ => by
      dsimp [h]; push_cast; field_simp
  rw [hfun]
  have hd : HasDerivAt (fun x => ∑ v ∈ range (m + 2),
      ((m + 1).choose v : ℝ) * x ^ v * (1 - x) ^ (m + 1 - v) * h (m + 1 - v))
      (∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) *
        ((v : ℝ) * c ^ (v - 1) * (1 - c) ^ (m + 1 - v) -
          c ^ v * ((m + 1 - v : ℕ) : ℝ) * (1 - c) ^ (m - v)) * h (m + 1 - v)) c := by
    refine HasDerivAt.fun_sum fun v _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => x ^ v) ((v : ℝ) * c ^ (v - 1)) c := hasDerivAt_pow v c
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1 - v))
        (-(((m + 1 - v : ℕ) : ℝ) * (1 - c) ^ (m + 1 - v - 1))) c := by
      have hi : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
        ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (m + 1 - v) (1 - c)).comp c hi).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => ((m + 1).choose v : ℝ) * x ^ v * (1 - x) ^ (m + 1 - v) * h (m + 1 - v))
        (((m + 1).choose v : ℝ) *
          ((v : ℝ) * c ^ (v - 1) * (1 - c) ^ (m + 1 - v) +
            c ^ v * -(((m + 1 - v : ℕ) : ℝ) * (1 - c) ^ (m + 1 - v - 1))) * h (m + 1 - v)) c := by
      have hm1 := ((h1.mul h2).const_mul ((m + 1).choose v : ℝ)).mul_const (h (m + 1 - v))
      exact hm1.congr_of_eventuallyEq (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
    refine h3.congr_deriv ?_
    by_cases hv : v = 0
    · subst hv; simp
    · by_cases hvm : v = m + 1
      · subst hvm; simp
      · have he : m + 1 - v - 1 = m - v := by omega
        rw [he]; ring
  have hsum : ∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) *
      ((v : ℝ) * c ^ (v - 1) * (1 - c) ^ (m + 1 - v) -
        c ^ v * ((m + 1 - v : ℕ) : ℝ) * (1 - c) ^ (m - v)) * h (m + 1 - v) =
      -((m : ℝ) + 1) * ∑ v ∈ range (m + 1), (m.choose v : ℝ) * c ^ v * (1 - c) ^ (m - v) *
        (h (m + 1 - v) - h (m - v)) := by
    have hs1 : ∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) * (v : ℝ) * c ^ (v - 1) *
        (1 - c) ^ (m + 1 - v) * h (m + 1 - v) =
        ((m : ℝ) + 1) * ∑ v ∈ range (m + 1), (m.choose v : ℝ) * c ^ v * (1 - c) ^ (m - v) * h (m - v) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have hc := choose_shift m v
      rw [Nat.add_sub_add_right]
      push_cast
      linear_combination (c ^ v * (1 - c) ^ (m - v) * h (m - v)) * hc
    have hs2 : ∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) * ((m + 1 - v : ℕ) : ℝ) * c ^ v *
        (1 - c) ^ (m - v) * h (m + 1 - v) =
        ((m : ℝ) + 1) * ∑ v ∈ range (m + 1), (m.choose v : ℝ) * c ^ v * (1 - c) ^ (m - v) * h (m + 1 - v) := by
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≤ m := by have := mem_range.mp hv; omega
      have hc : ((m + 1).choose v : ℝ) * ((m + 1 - v : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.choose v : ℝ) := by
        have h1 := Nat.add_one_mul_choose_eq m v
        have h2 := Nat.choose_succ_right_eq (m + 1) v
        have h3 : (m + 1).choose v * (m + 1 - v) = (m + 1) * m.choose v := by
          rw [← h2]; have := Nat.add_one_mul_choose_eq m v; exact this.symm
        exact_mod_cast h3
      linear_combination (c ^ v * (1 - c) ^ (m - v) * h (m + 1 - v)) * hc
    have hsp : ∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) *
        ((v : ℝ) * c ^ (v - 1) * (1 - c) ^ (m + 1 - v) -
          c ^ v * ((m + 1 - v : ℕ) : ℝ) * (1 - c) ^ (m - v)) * h (m + 1 - v) =
        (∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) * (v : ℝ) * c ^ (v - 1) *
          (1 - c) ^ (m + 1 - v) * h (m + 1 - v)) -
        (∑ v ∈ range (m + 2), ((m + 1).choose v : ℝ) * ((m + 1 - v : ℕ) : ℝ) * c ^ v *
          (1 - c) ^ (m - v) * h (m + 1 - v)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [hsp, hs1, hs2, ← mul_sub, ← sum_sub_distrib, neg_mul, ← mul_neg]
    congr 1; rw [← sum_neg_distrib]; exact sum_congr rfl fun v _ => by ring
  refine (hd.const_mul (lamG * mT / ((m : ℝ) + 1))).congr_deriv ?_
  rw [hsum]
  have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hmne]
  rfl

/-- Two-sided difference-quotient bound on `mixedRU` for small `λ_L`:
`B ≤ (mixedRU c₁ - mixedRU c₂) / (c₂ - c₁) ≤ B * (1 + C_M * (1 - u 0))`. -/
lemma mixedRU_diff_bounds (M : HousemateLaw)
    (h3 : Summable (fun m : ℕ => (m : ℝ) ^ 3 * M.pmf m))
    (T : InfectiousPeriod) {lamL lamG : ℝ} (hl : 0 < lamL) (hg : 0 < lamG)
    {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₁) (hcd : c₁ < c₂) (hc2 : c₂ ≤ 1) :
    let B := lamG * mean T
    let C := ∑' m : ℕ, ((m : ℝ) + 1) * (m : ℝ) ^ 2 * M.pmf m
    B * (c₂ - c₁) ≤ mixedRU M (laplace T) (mean T) lamL lamG c₁ -
        mixedRU M (laplace T) (mean T) lamL lamG c₂ ∧
    mixedRU M (laplace T) (mean T) lamL lamG c₁ -
        mixedRU M (laplace T) (mean T) lamL lamG c₂ ≤
      B * (1 + C * (1 - laplace T lamL)) * (c₂ - c₁) := by
  intro B C
  set u := U (laplace T) lamL
  have hB : 0 < B := mul_pos hg T.mean_pos
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (by positivity)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T hl
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hε0 : 0 ≤ 1 - u 0 := by linarith [hu1]
  have hVs : ∀ c ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * RU (m + 1) (laplace T) (mean T) lamL lamG c) :=
    fun c hc => Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (by rw [RU_eq]; exact mul_nonneg hB.le (vw_moment_nonneg hu hu1 hanti m hc.1 hc.2)))
      (fun m => by
        rw [RU_eq]
        have := mul_le_mul_of_nonneg_left (vw_moment_le hu hu1 hanti m hc.1 hc.2) hB.le
        have := mul_le_mul_of_nonneg_left this (M.nonneg m); linarith)
      (M.summable_succ.mul_left B)
  have h2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * M.pmf m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (sq_nonneg _) (M.nonneg m)) (fun m => by
      have hm : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 ∨ m = 0 := by
        cases m with
        | zero => right; rfl
        | succ m =>
          left
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      rcases hm with h | rfl
      · exact mul_le_mul_of_nonneg_right h (M.nonneg m)
      · simp) h3
  have hCs : Summable (fun m : ℕ => ((m : ℝ) + 1) * (m : ℝ) ^ 2 * M.pmf m) :=
    (h3.add h2).congr fun m => by ring
  constructor
  · -- Lower bound from `vw_moment c = (1 - c) * (m + 1 - S_c)` and `S_mono`
    have hrow_lo : ∀ m : ℕ, B * (c₂ - c₁) ≤
        RU (m + 1) (laplace T) (mean T) lamL lamG c₁ - RU (m + 1) (laplace T) (mean T) lamL lamG c₂ := by
      intro m
      rw [RU_eq, RU_eq, ← mul_sub, vw_moment, vw_moment]
      have hA : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → Antitone (fun j => 1 - (1 - e) + (1 - e) * u j) := by
        intro e _ he1 i j hij; have := mul_le_mul_of_nonneg_left (hanti hij) (by linarith : 0 ≤ 1 - e); simp only; linarith
      have hP : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → ∀ j, 0 ≤ 1 - (1 - e) + (1 - e) * u j := by
        intro e _ he1 j; have := mul_nonneg (by linarith : 0 ≤ 1 - e) (hu j).le; linarith
      have hT : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → 1 - (1 - e) + (1 - e) * u 0 ≤ 1 := by
        intro e _ he1; have := mul_le_mul_of_nonneg_left hu1.le (by linarith : 0 ≤ 1 - e); linarith
      have hS := S_mono m _ _ (hA c₁ hc1 (hcd.le.trans hc2)) (hA c₂ (hc1.trans hcd.le) hc2)
        (hP c₁ hc1 (hcd.le.trans hc2)) (fun j => by
          have := mul_le_mul_of_nonneg_left ((hanti (Nat.zero_le j)).trans hu1.le) (by linarith : 0 ≤ c₂ - c₁)
          linarith) 1 (hT c₂ (hc1.trans hcd.le) hc2)
      have hSc1 := S_le _ (hA c₁ hc1 (hcd.le.trans hc2)) (hP c₁ hc1 (hcd.le.trans hc2)) m 1 (hT c₁ hc1 (hcd.le.trans hc2))
      rw [one_pow, mul_one] at hSc1
      have : c₂ - c₁ ≤ (1 - c₁) * ((m : ℝ) + 1 - S (fun j => 1 - (1 - c₁) + (1 - c₁) * u j) m 1) -
          (1 - c₂) * ((m : ℝ) + 1 - S (fun j => 1 - (1 - c₂) + (1 - c₂) * u j) m 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hB.le
    calc B * (c₂ - c₁) = ∑' m : ℕ, M.pmf m * (B * (c₂ - c₁)) := by rw [tsum_mul_right, M.sum_one, one_mul]
      _ ≤ ∑' m : ℕ, M.pmf m * (RU (m + 1) (laplace T) (mean T) lamL lamG c₁ -
            RU (m + 1) (laplace T) (mean T) lamL lamG c₂) :=
          (M.summable_pmf.mul_right _).tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (hrow_lo m) (M.nonneg m))
            (((hVs c₁ ⟨hc1, hcd.le.trans hc2⟩).sub (hVs c₂ ⟨hc1.trans hcd.le, hc2⟩)).congr fun m => by ring)
      _ = _ := by
          unfold mixedRU
          rw [← (hVs c₁ ⟨hc1, hcd.le.trans hc2⟩).tsum_sub (hVs c₂ ⟨hc1.trans hcd.le, hc2⟩)]
          exact tsum_congr fun m => by ring
  · -- Upper bound from `RU_hasDeriv` and `h(k) - h(k-1) ≤ 1 + (m+1) * m^2 * (1 - u 0)`
    have hrow_hi : ∀ m : ℕ,
        RU (m + 1) (laplace T) (mean T) lamL lamG c₁ - RU (m + 1) (laplace T) (mean T) lamL lamG c₂ ≤
        B * (1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0)) * (c₂ - c₁) := by
      intro m
      have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le
        (f := -fun x => RU (m + 1) (laplace T) (mean T) lamL lamG x)
        (C := B * (1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0)))
        (convex_Icc c₁ c₂)
        (by change ContinuousOn (fun x => -RU (m + 1) (laplace T) (mean T) lamL lamG x) _; unfold RU; fun_prop)
        (fun x _ => ((RU_hasDeriv m (laplace T) (mean T) lamL lamG x).neg).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := hc1.trans (interior_subset hx).1
          have hx1 : x ≤ 1 := (interior_subset hx).2.trans hc2
          rw [((RU_hasDeriv m (laplace T) (mean T) lamL lamG x).neg).deriv, neg_neg]
          refine mul_le_mul_of_nonneg_left ?_ hB.le
          have hsum_bin : ∑ v ∈ range (m + 1), (m.choose v : ℝ) * x ^ v * (1 - x) ^ (m - v) = 1 := by
            calc ∑ v ∈ range (m + 1), (m.choose v : ℝ) * x ^ v * (1 - x) ^ (m - v)
                = ∑ v ∈ range (m + 1), x ^ v * (1 - x) ^ (m - v) * (m.choose v : ℝ) :=
                  sum_congr rfl fun v _ => by ring
              _ = (x + (1 - x)) ^ m := (add_pow x (1 - x) m).symm
              _ = 1 := by rw [add_sub_cancel, one_pow]
          calc ∑ v ∈ range (m + 1), (m.choose v : ℝ) * x ^ v * (1 - x) ^ (m - v) *
                  ((((m + 1 - v : ℕ) : ℝ) * mu (laplace T) lamL (m + 1 - v)) -
                    (((m - v : ℕ) : ℝ) * mu (laplace T) lamL (m - v)))
              ≤ ∑ v ∈ range (m + 1), (m.choose v : ℝ) * x ^ v * (1 - x) ^ (m - v) *
                  (1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0)) := by
                refine sum_le_sum fun v hv => ?_
                have hv' : v ≤ m := Nat.le_of_lt_succ (mem_range.mp hv)
                have h1x : 0 ≤ 1 - x := by linarith
                have hbw : 0 ≤ (m.choose v : ℝ) * x ^ v * (1 - x) ^ (m - v) := by positivity
                refine mul_le_mul_of_nonneg_left ?_ hbw
                have hk_ge : mu (laplace T) lamL (m - v) ≥ if m - v = 0 then 0 else 1 := by
                  split_ifs with hz
                  · rw [hz]; simp [mu]
                  · obtain ⟨r, hr⟩ : ∃ r, m - v = r + 1 := ⟨m - v - 1, by omega⟩
                    rw [hr, mu_succ]
                    have := S_le u hanti (fun i => (hu i).le) r 1 hu1.le
                    rw [one_pow, mul_one] at this; linarith
                have hlo_h : ((m - v : ℕ) : ℝ) ≤ ((m - v : ℕ) : ℝ) * mu (laplace T) lamL (m - v) := by
                  by_cases hz : m - v = 0
                  · simp [hz]
                  · simp only [if_neg hz] at hk_ge
                    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hk_ge
                have hhi_h : mu (laplace T) lamL (m + 1 - v) ≤ 1 + (m : ℝ) ^ 2 * (1 - u 0) := by
                  have he : m + 1 - v = (m - v) + 1 := by omega
                  rw [he]
                  have hmu := mu_succ_le_one_add hu hu1 hanti (m - v)
                  have hle : ((m - v : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m v
                  have hsq : ((m - v : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
                  linarith [mul_le_mul_of_nonneg_right hsq hε0]
                have hmv_eq : ((m + 1 - v : ℕ) : ℝ) = ((m - v : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show m + 1 - v = (m - v) + 1 by omega)
                have hmv_le : ((m + 1 - v : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
                  exact_mod_cast (Nat.sub_le (m + 1) v)
                have hmul_hi : ((m + 1 - v : ℕ) : ℝ) * mu (laplace T) lamL (m + 1 - v) ≤
                    ((m + 1 - v : ℕ) : ℝ) * (1 + (m : ℝ) ^ 2 * (1 - u 0)) :=
                  mul_le_mul_of_nonneg_left hhi_h (Nat.cast_nonneg _)
                have hterm : ((m + 1 - v : ℕ) : ℝ) * ((m : ℝ) ^ 2 * (1 - u 0)) ≤
                    ((m : ℝ) + 1) * ((m : ℝ) ^ 2 * (1 - u 0)) :=
                  mul_le_mul_of_nonneg_right hmv_le (mul_nonneg (sq_nonneg _) hε0)
                linarith
            _ = 1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0) := by rw [← sum_mul, hsum_bin, one_mul])
        c₁ (Set.left_mem_Icc.mpr hcd.le) c₂ (Set.right_mem_Icc.mpr hcd.le) hcd.le
      dsimp only [Pi.neg_apply] at hmvt
      linarith
    calc mixedRU M (laplace T) (mean T) lamL lamG c₁ -
            mixedRU M (laplace T) (mean T) lamL lamG c₂
        = ∑' m : ℕ, M.pmf m * (RU (m + 1) (laplace T) (mean T) lamL lamG c₁ -
            RU (m + 1) (laplace T) (mean T) lamL lamG c₂) := by
          unfold mixedRU
          rw [← (hVs c₁ ⟨hc1, hcd.le.trans hc2⟩).tsum_sub (hVs c₂ ⟨hc1.trans hcd.le, hc2⟩)]
          exact tsum_congr fun m => by ring
      _ ≤ ∑' m : ℕ, M.pmf m * (B * (1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0)) * (c₂ - c₁)) :=
          (((hVs c₁ ⟨hc1, hcd.le.trans hc2⟩).sub (hVs c₂ ⟨hc1.trans hcd.le, hc2⟩)).congr fun m => by ring).tsum_le_tsum
            (fun m => mul_le_mul_of_nonneg_left (hrow_hi m) (M.nonneg m))
            (((M.summable_pmf.mul_left (B * (c₂ - c₁))).add (hCs.mul_left (B * (c₂ - c₁) * (1 - u 0)))).congr fun m => by ring)
      _ = B * (1 + C * (1 - laplace T lamL)) * (c₂ - c₁) := by
          have heq : (fun m : ℕ => M.pmf m * (B * (1 + ((m : ℝ) + 1) * (m : ℝ) ^ 2 * (1 - u 0)) * (c₂ - c₁))) =
              fun m : ℕ => (B * (c₂ - c₁)) * M.pmf m + (B * (c₂ - c₁) * (1 - u 0)) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * M.pmf m) := by
            ext m; ring
          rw [heq, (M.summable_pmf.mul_left _).tsum_add (hCs.mul_left _), tsum_mul_left, tsum_mul_left, M.sum_one]
          change B * (c₂ - c₁) * 1 + B * (c₂ - c₁) * (1 - u 0) * C = _
          have hu0e : u 0 = laplace T lamL := by simp [u, U]
          rw [hu0e]; ring

/-- `πHat(lamL) → 1 / B` as `lamL → 0⁺` for any `HousemateLaw` and `B = lamG * mean T > 1`. -/
lemma tendsto_piHat_zero (M : HousemateLaw) (T : InfectiousPeriod) {lamG : ℝ}
    (hg : 0 < lamG) (hB : 1 < lamG * mean T) :
    ∀ δ > 0, ∀ᶠ lamL in nhdsWithin 0 (Set.Ioi 0), ∀ πHat : ℝ,
      πHat ∈ Set.Ioo (0 : ℝ) 1 → mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 →
      |πHat - (lamG * mean T)⁻¹| < δ := by
  have _ := hg
  intro δ hδ
  set B := lamG * mean T
  have hBpos : 0 < B := by linarith
  have hC : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ 2 * M.pmf m → True := fun _ => trivial
  -- Use `|mixedRDI lamL x - B * x| ≤ B * (∑' m^2 pmf) * (1 - u 0)`? Better: use `tendsto_tsum` directly!
  have hRDI_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun lamL : ℝ => mixedRDI M (laplace T) (mean T) lamL lamG x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B * x)) := by
    intro x hx
    have hrow : ∀ lamL > 0, mixedRDI M (laplace T) (mean T) lamL lamG x =
        ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m x) :=
      fun lamL _ => tsum_congr fun m => by rw [RDI_eq _ _ _ _ _ m]; rfl
    have hlim : Tendsto (fun lamL : ℝ => ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' m : ℕ, M.pmf m * (B * x))) := by
      refine tendsto_tsum_of_dominated_convergence (M.summable_succ.mul_right B) ?_ ?_
      · intro m
        have hEf : Tendsto (fun lamL : ℝ => Ef (U (laplace T) lamL) m x) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ j ∈ range (m + 1), ((j : ℝ) + 1) * (if j = 0 then x else 0))) := by
          unfold Ef w
          refine tendsto_finsetSum _ fun j _ => ?_
          have hu_lim : ∀ i : ℕ, Tendsto (fun lamL : ℝ => U (laplace T) lamL i)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := fun i => by
            have := tendsto_one_sub_laplace_div T (i + 1)
            have hmul : Tendsto (fun lamL : ℝ => (1 - laplace T (((i + 1 : ℕ) : ℝ) * lamL)) / lamL * lamL)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (((i + 1 : ℕ) : ℝ) * mean T * 0)) :=
              this.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
            rw [mul_zero] at hmul
            have : Tendsto (fun lamL : ℝ => 1 - (1 - laplace T (((i + 1 : ℕ) : ℝ) * lamL)))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
              tendsto_const_nhds.sub (hmul.congr' (by
                filter_upwards [self_mem_nhdsWithin] with lamL hlam
                have hlp : 0 < lamL := hlam
                field_simp [hlp.ne']))
            simpa [U] using this
          have hG_lim : ∀ i : ℕ, Tendsto (fun lamL : ℝ => G (U (laplace T) lamL) i 1)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (if i = 0 then 1 else 0)) := by
            intro i; cases i with
            | zero => simp [G_zero]
            | succ i =>
              simp only [Nat.succ_ne_zero, if_false]
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
                (show Tendsto (fun lamL : ℝ => ((i + 1).factorial : ℝ) *
                    (((i + 1 : ℕ) : ℝ) * (1 - laplace T lamL)) ^ (i + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
                  have h1 : Tendsto (fun lamL : ℝ => 1 - laplace T lamL) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                    have := (tendsto_one_sub_laplace_div T 1).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
                    rw [mul_zero] at this
                    exact this.congr' (by
                      filter_upwards [self_mem_nhdsWithin] with lamL hlam
                      have hlp : 0 < lamL := hlam
                      simp only [Nat.cast_one, one_mul]
                      exact div_mul_cancel₀ _ hlp.ne')
                  simpa using ((h1.const_mul _).pow (i + 1)).const_mul _) ?_ ?_
              · filter_upwards [self_mem_nhdsWithin] with lamL hlam
                have hlp : 0 < lamL := hlam
                have hanti : Antitone (U (laplace T) lamL) := fun a b hab =>
                  laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) hlp.le)
                have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
                exact (G_pos (i + 1) _ hanti 1 hu1).le
              · filter_upwards [self_mem_nhdsWithin] with lamL hlam
                have hlp : 0 < lamL := hlam
                have hanti : Antitone (U (laplace T) lamL) := fun a b hab =>
                  laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) hlp.le)
                have hle1 : ∀ k, U (laplace T) lamL k ≤ 1 := fun k =>
                  (laplace_lt_one T (mul_pos (by exact_mod_cast Nat.succ_pos k) hlp)).le
                calc G (U (laplace T) lamL) (i + 1) 1
                    ≤ ((i + 1).factorial : ℝ) * ∏ k ∈ range (i + 1), (1 - U (laplace T) lamL k) :=
                      G_le_factorial_prod (i + 1) _ hanti hle1
                  _ ≤ ((i + 1).factorial : ℝ) * ∏ _k ∈ range (i + 1), (((i + 1 : ℕ) : ℝ) * (1 - laplace T lamL)) := by
                      refine mul_le_mul_of_nonneg_left (prod_le_prod (fun k _ => by linarith [hle1 k]) fun k hk => ?_) (by positivity)
                      calc 1 - U (laplace T) lamL k
                          ≤ ((k + 1 : ℕ) : ℝ) * (1 - laplace T lamL) := one_sub_laplace_mul_le T (k + 1) hlp.le
                        _ ≤ ((i + 1 : ℕ) : ℝ) * (1 - laplace T lamL) :=
                            mul_le_mul_of_nonneg_right (by exact_mod_cast (by have := mem_range.mp hk; omega : k + 1 ≤ i + 1))
                              (by linarith [laplace_lt_one T hlp])
                  _ = ((i + 1).factorial : ℝ) * (((i + 1 : ℕ) : ℝ) * (1 - laplace T lamL)) ^ (i + 1) := by
                      rw [prod_const, card_range]
          have hlim_j := (((hu_lim j).pow (m - j)).const_mul (m.choose j : ℝ)).mul (hG_lim j) |>.mul_const (x ^ (j + 1)) |>.const_mul ((j : ℝ) + 1)
          refine hlim_j.trans_eq ?_
          cases j <;> simp
        have hsum_val : ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * (if j = 0 then x else 0) = x := by
          rw [sum_range_succ']; simp
        rw [hsum_val] at hEf
        exact (hEf.const_mul B).const_mul (M.pmf m)
      · filter_upwards [self_mem_nhdsWithin] with lamL hlam m
        have hlp : 0 < lamL := hlam
        have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
        have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
        have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
          laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
        rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (mul_nonneg hBpos.le (Ef_nonneg hu hu1 hanti m hx.1)))]
        have hle := Ef_le hu hu1 hanti m hx.1 hx.2
        have hpmf := M.nonneg m
        calc M.pmf m * (B * Ef (U (laplace T) lamL) m x)
            ≤ M.pmf m * (B * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hBpos.le) hpmf
          _ = M.pmf m * ((m : ℝ) + 1) * B := by ring
    rw [tsum_mul_right, M.sum_one, one_mul] at hlim
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hrow lamL hlam).symm)
  set x₁ := max (B⁻¹ - δ / 2) (B⁻¹ / 2)
  set x₂ := min (B⁻¹ + δ / 2) ((B⁻¹ + 1) / 2)
  have hBinv0 : 0 < B⁻¹ := inv_pos.mpr hBpos
  have hBinv1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
  have hx10 : 0 < x₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hx1_lt : x₁ < B⁻¹ := max_lt (by linarith) (by linarith)
  have hx2_gt : B⁻¹ < x₂ := lt_min (by linarith) (by linarith)
  have hx21 : x₂ < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hl1 : B * x₁ < 1 := by calc B * x₁ < B * B⁻¹ := mul_lt_mul_of_pos_left hx1_lt hBpos
    _ = 1 := mul_inv_cancel₀ hBpos.ne'
  have hl2 : 1 < B * x₂ := by calc (1 : ℝ) = B * B⁻¹ := (mul_inv_cancel₀ hBpos.ne').symm
    _ < B * x₂ := mul_lt_mul_of_pos_left hx2_gt hBpos
  have h1 := (tendsto_order.mp (hRDI_zero x₁ ⟨hx10.le, (hx1_lt.trans hBinv1).le⟩)).2 1 hl1
  have h2 := (tendsto_order.mp (hRDI_zero x₂ ⟨(hBinv0.trans hx2_gt).le, hx21.le⟩)).1 1 hl2
  filter_upwards [h1, h2, self_mem_nhdsWithin] with lamL hlt1 hgt2 hlam πHat hπh heq
  have hlp : 0 < lamL := hlam
  have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
  have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
  have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
    laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
  have hDmono : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      mixedRDI M (laplace T) (mean T) lamL lamG a < mixedRDI M (laplace T) (mean T) lamL lamG b := by
    intro a b ha hab hb
    have hDs : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (B * Ef (U (laplace T) lamL) m z)) :=
      fun z hz => Summable.of_nonneg_of_le
        (fun m => mul_nonneg (M.nonneg m) (mul_nonneg hBpos.le (Ef_nonneg hu hu1 hanti m hz.1)))
        (fun m => by
          have := mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hz.1 hz.2) hBpos.le
          have := mul_le_mul_of_nonneg_left this (M.nonneg m); linarith)
        (M.summable_succ.mul_left B)
    obtain ⟨m₀, _, hm₀⟩ := M.has_pos
    have hrow : ∀ z, mixedRDI M (laplace T) (mean T) lamL lamG z =
        ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m z) :=
      fun z => tsum_congr fun m => by rw [RDI_eq _ _ _ _ _ m]; rfl
    rw [hrow a, hrow b]
    exact (hDs a ⟨ha, hab.le.trans hb⟩).tsum_lt_tsum (i := m₀)
      (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ef_strictMono hu hu1 hanti m ha hab).le hBpos.le) (M.nonneg m))
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Ef_strictMono hu hu1 hanti m₀ ha hab) hBpos) hm₀)
      (hDs b ⟨ha.trans hab.le, hb⟩)
  have hL : x₁ < πHat := by
    by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
    · have := hDmono πHat x₁ hπh.1.le h (hx1_lt.trans hBinv1).le; rw [heq] at this; linarith
    · rw [← h, heq] at hlt1; exact lt_irrefl 1 hlt1
  have hU : πHat < x₂ := by
    by_contra hc; rcases (not_lt.mp hc).lt_or_eq with h | h
    · have := hDmono x₂ πHat (hBinv0.trans hx2_gt).le h hπh.2.le; rw [heq] at this; linarith
    · rw [h, heq] at hgt2; exact lt_irrefl 1 hgt2
  rw [abs_lt]; constructor <;> linarith [le_max_left (B⁻¹ - δ / 2) (B⁻¹ / 2), min_le_left (B⁻¹ + δ / 2) ((B⁻¹ + 1) / 2)]

/-- Helper: `meanM M - varM M = meanM M ^ 2 - factM2 M`. -/
lemma meanM_sub_varM (M : HousemateLaw) (h2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * M.pmf m)) :
    meanM M - varM M = meanM M ^ 2 - factM2 M := by
  unfold varM factM2 meanM
  have hf : (fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * M.pmf m) =
      fun m : ℕ => (m : ℝ) ^ 2 * M.pmf m - (m : ℝ) * M.pmf m := by ext m; ring
  rw [hf, h2.tsum_sub M.summable_mean]; ring

private lemma mixedRDI_strictMono_fin (M : HousemateLaw) (T : InfectiousPeriod) {lamL lamG a b : ℝ}
    (hl : 0 < lamL) (hg : 0 < lamG) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    mixedRDI M (laplace T) (mean T) lamL lamG a < mixedRDI M (laplace T) (mean T) lamL lamG b := by
  set B := lamG * mean T
  have hB : 0 < B := mul_pos hg T.mean_pos
  have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hl.le)
  have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hl
  have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
    laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hl.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hDs : ∀ z ∈ Set.Icc (0 : ℝ) 1, Summable (fun m : ℕ => M.pmf m * (B * Ef (U (laplace T) lamL) m z)) :=
    fun z hz => Summable.of_nonneg_of_le
      (fun m => mul_nonneg (M.nonneg m) (mul_nonneg hB.le (Ef_nonneg hu hu1 hanti m hz.1)))
      (fun m => by
        have := mul_le_mul_of_nonneg_left (Ef_le hu hu1 hanti m hz.1 hz.2) hB.le
        have := mul_le_mul_of_nonneg_left this (M.nonneg m); linarith)
      (M.summable_succ.mul_left B)
  obtain ⟨m₀, _, hm₀⟩ := M.has_pos
  have hrow : ∀ z, mixedRDI M (laplace T) (mean T) lamL lamG z =
      ∑' m : ℕ, M.pmf m * (B * Ef (U (laplace T) lamL) m z) :=
    fun z => tsum_congr fun m => by rw [RDI_eq _ _ _ _ _ m]; rfl
  rw [hrow a, hrow b]
  exact (hDs a ⟨ha, hab.le.trans hb⟩).tsum_lt_tsum (i := m₀)
    (fun m => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ef_strictMono hu hu1 hanti m ha hab).le hB.le) (M.nonneg m))
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Ef_strictMono hu hu1 hanti m₀ ha hab) hB) hm₀)
    (hDs b ⟨ha.trans hab.le, hb⟩)

private lemma small_lamL_split_eq (M : HousemateLaw) (T : InfectiousPeriod) {lamL lamG π p : ℝ}
    (hl : 0 < lamL) (hg : 0 < lamG)
    (hπ : π ∈ Set.Ioo (0 : ℝ) 1) (hRDI : mixedRDI M (laplace T) (mean T) lamL lamG π = 1)
    (hp_def : p = mixedSurv M (laplace T) lamL π) (hp0 : 0 < p) (hpπ : p < π) :
    (1 - mixedRU M (laplace T) (mean T) lamL lamG (1 - p)) / lamL ^ 2 =
    (lamG * mean T) * ((mixedD M (U (laplace T) lamL) π 1 - mixedU M (U (laplace T) lamL) p 1) / lamL ^ 2 +
      (∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1),
        (j : ℝ) * (w (U (laplace T) lamL) m j * π ^ (j + 1) -
          vw (U (laplace T) lamL) m (1 - p) j)) / lamL ^ 2) := by
  have _ := hg
  set B := lamG * mean T
  set u := U (laplace T) lamL
  have hu : ∀ j, 0 < u j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hl.le)
  have hu1 : u 0 < 1 := by simpa [u, U] using laplace_lt_one T hl
  have hanti : Antitone u := fun i j hij =>
    laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hl.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
  have hp1 : p < 1 := hpπ.trans hπ.2
  have hDid := mixed_D_identities M (mT := mean T) (lamG := lamG) (laplace_zero T) hu hu1 hanti hπ.1.le hπ.2.le
  have hUid := mixed_U_identities M (mT := mean T) (lamG := lamG) hu hu1 hanti hp0.le hp1.le
  have hmass_eq : (∑' j : ℕ, mixedD M u π j) = ∑' j : ℕ, mixedU M u p j := by
    rw [← hDid.2.1, hUid.2.1, ← hp_def]
  have hR_sub : 1 - mixedRU M (laplace T) (mean T) lamL lamG (1 - p) =
      B * ∑' j : ℕ, (j : ℝ) * (mixedD M u π j - mixedU M u p j) := by
    calc 1 - mixedRU M (laplace T) (mean T) lamL lamG (1 - p)
        = mixedRDI M (laplace T) (mean T) lamL lamG π -
          mixedRU M (laplace T) (mean T) lamL lamG (1 - p) := by rw [hRDI]
      _ = B * ∑' j : ℕ, (j : ℝ) * (mixedD M u π j - mixedU M u p j) := by
          rw [hDid.2.2.2, hUid.2.2.2, ← mul_sub]
          congr 1
          rw [← hDid.2.2.1.tsum_sub hUid.2.2.1, ← sub_zero (∑' j : ℕ, _),
            ← show (∑' j : ℕ, (mixedD M u π j - mixedU M u p j)) = 0 by
                rw [hDid.1.tsum_sub hUid.1, hmass_eq, sub_self],
            ← (hDid.2.2.1.sub hUid.2.2.1).tsum_sub (hDid.1.sub hUid.1)]
          exact tsum_congr fun j => by ring
  have hjd : Summable (fun j : ℕ => (j : ℝ) * (mixedD M u π j - mixedU M u p j)) :=
    ((hDid.2.2.1.sub hUid.2.2.1).sub (hDid.1.sub hUid.1)).congr fun j => by ring
  rw [hR_sub, ← hjd.sum_add_tsum_nat_add 2]
  rw [sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
  have hsD2 : Summable (fun m : ℕ => M.pmf m * ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w u m j * π ^ (j + 1))) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (sum_nonneg fun j hj => by
      have hw := (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_Ico.mp hj).2)).le
      exact mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hw (pow_nonneg hπ.1.le (j + 1)))))
      (fun m => mul_le_mul_of_nonneg_left ?_ (M.nonneg m)) M.summable_succ
    calc ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w u m j * π ^ (j + 1))
        ≤ ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * (w u m j * π ^ (j + 1)) :=
          (sum_le_sum fun (j : ℕ) hj =>
            mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
              (mul_nonneg (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_Ico.mp hj).2)).le (pow_nonneg hπ.1.le _))).trans
          (sum_le_sum_of_subset_of_nonneg (fun (j : ℕ) hj => mem_range.mpr (mem_Ico.mp hj).2)
            fun (j : ℕ) hj _ => mul_nonneg (by positivity)
              (mul_nonneg (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_range.mp hj))).le (pow_nonneg hπ.1.le _)))
      _ ≤ (m : ℝ) + 1 := Ef_le hu hu1 hanti m hπ.1.le hπ.2.le
  have hv_nn : ∀ k, 0 ≤ 1 - p + p * u k := fun k => add_nonneg (by linarith) (mul_nonneg hp0.le (hu k).le)
  have hanti' : Antitone (fun k => 1 - p + p * u k) := fun a b hab =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hanti hab) hp0.le)
  have hv1 : 1 - p + p * u 0 ≤ 1 := by linarith [mul_le_of_le_one_right hp0.le hu1.le]
  have hsU2 : Summable (fun m : ℕ => M.pmf m * ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw u m (1 - p) j) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (sum_nonneg fun j _ => by
      rw [vw_eq, sub_sub_cancel]
      exact mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hp0.le (w_nonneg hv_nn hv1 hanti' m j))))
      (fun m => mul_le_mul_of_nonneg_left ?_ (M.nonneg m)) M.summable_succ
    calc ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw u m (1 - p) j
        ≤ ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw u m (1 - p) j :=
          (sum_le_sum fun j _ => by
            rw [vw_eq, sub_sub_cancel]
            exact mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
              (mul_nonneg hp0.le (w_nonneg hv_nn hv1 hanti' m j))).trans
          (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
            fun j _ _ => by
              rw [vw_eq, sub_sub_cancel]
              exact mul_nonneg (by positivity) (mul_nonneg hp0.le (w_nonneg hv_nn hv1 hanti' m j)))
      _ ≤ (m : ℝ) + 1 := vw_moment_le hu hu1 hanti m (by linarith) (by linarith)
  have hrowD := tsum_mixed_factor (M := M) (u := u)
    (wt := fun j : ℕ => if 2 ≤ j then (j : ℝ) else 0) (c := fun j => π ^ (j + 1))
    (x := u) (fun j => by split_ifs <;> positivity)
    (fun j => pow_nonneg hπ.1.le _) (fun j => (hu j).le) hu hu1 hanti (by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (sum_nonneg fun j _ => by
        have hG := (G_pos j _ hanti 1 hu1).le
        have huj := (hu j).le
        have hπ0 := hπ.1.le
        split_ifs <;> positivity))
        (fun m => mul_le_mul_of_nonneg_left ?_ (M.nonneg m)) M.summable_succ
      calc _ ≤ Ef u m π := sum_le_sum fun j _ => by
            have hG := (G_pos j _ hanti 1 hu1).le
            have huj := (hu j).le
            have hπ0 := hπ.1.le
            have hw_nn : 0 ≤ (m.choose j : ℝ) * u j ^ (m - j) * G u j 1 * π ^ (j + 1) := by positivity
            have hw_eq : w u m j * π ^ (j + 1) = (m.choose j : ℝ) * u j ^ (m - j) * G u j 1 * π ^ (j + 1) := by rw [w]
            split_ifs
            · calc (j : ℝ) * ((m.choose j : ℝ) * G u j 1 * π ^ (j + 1) * u j ^ (m - j))
                  = (j : ℝ) * ((m.choose j : ℝ) * u j ^ (m - j) * G u j 1 * π ^ (j + 1)) := by ring
                _ ≤ ((j : ℝ) + 1) * ((m.choose j : ℝ) * u j ^ (m - j) * G u j 1 * π ^ (j + 1)) :=
                    mul_le_mul_of_nonneg_right (by linarith) hw_nn
                _ = ((j : ℝ) + 1) * (w u m j * π ^ (j + 1)) := by rw [hw_eq]
            · simp only [zero_mul, hw_eq]
              exact mul_nonneg (by positivity) hw_nn
        _ ≤ (m : ℝ) + 1 := Ef_le hu hu1 hanti m hπ.1.le hπ.2.le)
  have hrowU := tsum_mixed_factor (M := M) (u := u)
    (wt := fun j : ℕ => if 2 ≤ j then (j : ℝ) else 0) (c := fun j => p ^ (j + 1))
    (x := fun j => 1 - p + p * u j) (fun j => by split_ifs <;> positivity)
    (fun j => pow_nonneg hp0.le _) hv_nn hu hu1 hanti (by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (sum_nonneg fun j _ => by
        have hG := (G_pos j _ hanti 1 hu1).le
        have hx := hv_nn j
        have hp0l := hp0.le
        split_ifs <;> positivity))
        (fun m => mul_le_mul_of_nonneg_left ?_ (M.nonneg m)) M.summable_succ
      calc _ ≤ ∑ j ∈ range (m + 1), ((j : ℝ) + 1) * vw u m (1 - p) j := sum_le_sum fun j _ => by
            have hG := (G_pos j _ hanti 1 hu1).le
            have hx := hv_nn j
            have hp0l := hp0.le
            have hvw_nn : 0 ≤ (m.choose j : ℝ) * (1 - p + p * u j) ^ (m - j) * G u j 1 * p ^ (j + 1) := by positivity
            have hvw_eq : vw u m (1 - p) j = (m.choose j : ℝ) * (1 - p + p * u j) ^ (m - j) * G u j 1 * p ^ (j + 1) := by
              rw [vw, sub_sub_cancel]; ring
            split_ifs
            · calc (j : ℝ) * ((m.choose j : ℝ) * G u j 1 * p ^ (j + 1) * (1 - p + p * u j) ^ (m - j))
                  = (j : ℝ) * ((m.choose j : ℝ) * (1 - p + p * u j) ^ (m - j) * G u j 1 * p ^ (j + 1)) := by ring
                _ ≤ ((j : ℝ) + 1) * ((m.choose j : ℝ) * (1 - p + p * u j) ^ (m - j) * G u j 1 * p ^ (j + 1)) :=
                    mul_le_mul_of_nonneg_right (by linarith) hvw_nn
                _ = ((j : ℝ) + 1) * vw u m (1 - p) j := by rw [hvw_eq]
            · simp only [zero_mul, hvw_eq]
              exact mul_nonneg (by positivity) hvw_nn
        _ ≤ (m : ℝ) + 1 := vw_moment_le hu hu1 hanti m (by linarith) (by linarith))
  have hLHS : (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * (mixedD M u π (j + 2) - mixedU M u p (j + 2))) =
      (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * mixedD M u π j) -
      (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * mixedU M u p j) := by
    have hs1 : Summable (fun j : ℕ => (if 2 ≤ j then (j : ℝ) else 0) * mixedD M u π j) := hrowD.1
    have hs2 : Summable (fun j : ℕ => (if 2 ≤ j then (j : ℝ) else 0) * mixedU M u p j) := hrowU.1
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).sum_add_tsum_nat_add 2]
    rw [sum_range_succ, sum_range_one]
    simp only [show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 1) by decide, ite_false, zero_mul, sub_self, zero_add]
    exact tsum_congr fun j => by
      rw [show (if 2 ≤ j + 2 then ((j + 2 : ℕ) : ℝ) else 0) = ((j + 2 : ℕ) : ℝ) from if_pos (Nat.le_add_left 2 j)]
      ring
  have hD_swap : (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * mixedD M u π j) =
      ∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w u m j * π ^ (j + 1)) := by
    change (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * (G u j 1 * π ^ (j + 1) * pgfDeriv M j (u j))) = _
    rw [← hrowD.2]
    refine tsum_congr fun m => by
      congr 1
      rw [← sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)]
      · refine sum_congr rfl fun j hj => by rw [if_pos (mem_Ico.mp hj).1, w]; ring
      · intro j hj_r hj; rw [if_neg (fun h2 => hj (mem_Ico.mpr ⟨h2, mem_range.mp hj_r⟩))]; ring
  have hU_swap : (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * mixedU M u p j) =
      ∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw u m (1 - p) j := by
    change (∑' j : ℕ, (if 2 ≤ j then (j : ℝ) else 0) * (G u j 1 * p ^ (j + 1) * pgfDeriv M j (1 - p + p * u j))) = _
    rw [← hrowU.2]
    refine tsum_congr fun m => by
      congr 1
      rw [← sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)]
      · refine sum_congr rfl fun j hj => by rw [if_pos (mem_Ico.mp hj).1, vw, sub_sub_cancel]; ring
      · intro j hj_r hj; rw [if_neg (fun h2 => hj (mem_Ico.mpr ⟨h2, mem_range.mp hj_r⟩))]; ring
  have htail_swap : (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * (mixedD M u π (j + 2) - mixedU M u p (j + 2))) =
      ∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w u m j * π ^ (j + 1) - vw u m (1 - p) j) := by
    rw [hLHS, hD_swap, hU_swap, ← hsD2.tsum_sub hsU2]
    refine tsum_congr fun m => by rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [htail_swap]; field_simp [hl.ne']

/-- **Theorem (Universal small-`λ_L` dispersion dichotomy)**: for any `HousemateLaw` `M`
with finite third moment, any `T : InfectiousPeriod` (no second moment required), and
any `λ_G > 0` with `B = λ_G * E[T_I] > 1`, writing `πHat(λ_L)` for the unique critical
escape probability and `h_C(λ_L)` for the unique critical vaccination coverage:
- `Var(M) > E[M]` implies `h̃_D(λ_L) < h_C(λ_L)` for all sufficiently small `λ_L > 0`;
- `Var(M) < E[M]` implies `h_C(λ_L) < h̃_D(λ_L)` for all sufficiently small `λ_L > 0`.

This follows from the exact `λ_L^2` asymptotic
`((mixedRDI πHat - mixedRU (1 - p(πHat))) / λ_L^2) → 2 * (E[T_I])^2 * B⁻¹ * (1 - B⁻¹) * (E[M] - Var(M))`
established inside the proof. -/
theorem small_lamL_dispersion_dichotomy (M : HousemateLaw)
    (h3 : Summable (fun m : ℕ => (m : ℝ) ^ 3 * M.pmf m))
    (T : InfectiousPeriod) {lamG : ℝ} (hg : 0 < lamG) (hB : 1 < lamG * mean T) :
    (meanM M < varM M →
      ∀ᶠ lamL in nhdsWithin 0 (Set.Ioi 0), MixedHerdLt M (laplace T) (mean T) lamL lamG) ∧
    (varM M < meanM M →
      ∀ᶠ lamL in nhdsWithin 0 (Set.Ioi 0), MixedHerdGt M (laplace T) (mean T) lamL lamG) := by
  set B := lamG * mean T
  have hBpos : 0 < B := by linarith
  have hBinv0 : 0 < B⁻¹ := inv_pos.mpr hBpos
  have hBinv1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
  have h2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * M.pmf m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (sq_nonneg _) (M.nonneg m)) (fun m => by
      cases m with
      | zero => simp
      | succ m =>
        have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        exact mul_le_mul_of_nonneg_right (by nlinarith) (M.nonneg _)) h3
  have hfact_s : Summable (fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * M.pmf m) :=
    (h2.sub M.summable_mean).congr fun m => by ring
  -- Choose canonical roots `(hC lamL, κHat lamL, πHat lamL)` for `lamL > 0`
  have hex : ∀ lamL : ℝ, 0 < lamL →
      ∃ hC κHat πHat : ℝ,
        (hC ∈ Set.Ioo (0 : ℝ) 1 ∧ mixedRU M (laplace T) (mean T) lamL lamG hC = 1 ∧
          ∀ c ∈ Set.Ioo (0 : ℝ) 1, mixedRU M (laplace T) (mean T) lamL lamG c = 1 → c = hC) ∧
        (κHat ∈ Set.Ioo (1 / mixedRstar M (laplace T) (mean T) lamL lamG) 1 ∧
          πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
          πHat = Real.exp (-(κHat * lamG * mean T * (1 - mixedSurv M (laplace T) lamL πHat))) ∧
          (∀ π ∈ Set.Ioo (0 : ℝ) 1,
            π = Real.exp (-(κHat * lamG * mean T * (1 - mixedSurv M (laplace T) lamL π))) → π = πHat) ∧
          mixedRDI M (laplace T) (mean T) lamL lamG πHat = 1 ∧
          ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ π ∈ Set.Ioo (0 : ℝ) 1,
            π = Real.exp (-(κ * lamG * mean T * (1 - mixedSurv M (laplace T) lamL π))) →
            mixedRDI M (laplace T) (mean T) lamL lamG π = 1 → κ = κHat ∧ π = πHat) ∧
        0 < mixedSurv M (laplace T) lamL πHat ∧
        mixedSurv M (laplace T) lamL πHat < πHat ∧
        1 - mixedSurv M (laplace T) lamL πHat ∈ Set.Ioo (0 : ℝ) 1 ∧
        (mixedRU M (laplace T) (mean T) lamL lamG (1 - mixedSurv M (laplace T) lamL πHat) < 1 →
          hC < 1 - mixedSurv M (laplace T) lamL πHat) ∧
        (1 < mixedRU M (laplace T) (mean T) lamL lamG (1 - mixedSurv M (laplace T) lamL πHat) →
          1 - mixedSurv M (laplace T) lamL πHat < hC) := by
    intro lamL hl
    have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
    have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hl
    have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
      laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hl.le)
    exact mixed_exists_unique M (laplace_zero T) hu hu1 hanti hBpos (small_lamL_Rstar_gt M T hl hg hB)
  classical
  let πF : ℝ → ℝ := fun lamL => if h : 0 < lamL then (hex lamL h).choose_spec.choose_spec.choose else B⁻¹
  let pF : ℝ → ℝ := fun lamL => mixedSurv M (laplace T) lamL (πF lamL)
  let εF : ℝ → ℝ := fun lamL => 1 - laplace T lamL
  have hπF_spec : ∀ lamL (h : 0 < lamL), πF lamL ∈ Set.Ioo (0 : ℝ) 1 ∧
      mixedRDI M (laplace T) (mean T) lamL lamG (πF lamL) = 1 ∧
      0 < pF lamL ∧ pF lamL < πF lamL := by
    intro lamL h
    simp only [πF, pF, dif_pos h]
    have hs := (hex lamL h).choose_spec.choose_spec.choose_spec
    exact ⟨hs.2.1.2.1, hs.2.1.2.2.2.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hπ_lim : Tendsto πF (nhdsWithin 0 (Set.Ioi 0)) (nhds B⁻¹) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [tendsto_piHat_zero M T hg hB δ hδ, self_mem_nhdsWithin] with lamL hbr hlam
    have hs := hπF_spec lamL hlam
    rw [Real.dist_eq]; exact hbr (πF lamL) hs.1 hs.2.1
  have hε_lim : Tendsto (fun lamL => εF lamL / lamL) (nhdsWithin 0 (Set.Ioi 0)) (nhds (mean T)) := by
    simpa [εF] using tendsto_one_sub_laplace_div T 1
  have hε_zero : Tendsto εF (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := hε_lim.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at h1
    exact h1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lamL hlam
      have hlp : 0 < lamL := hlam
      exact div_mul_cancel₀ _ hlp.ne')
  have hε_le : ∀ lamL (h : 0 < lamL), εF lamL ≤ lamL * mean T := fun lamL h =>
    one_sub_laplace_le_mul_mean T h.le
  -- Bound `0 ≤ π - p ≤ E[M] * ε` (actually `∑ m * M.pmf m * π * ε`), and compute `(π - p) / lamL`
  have hp_sub_lim : Tendsto (fun lamL => (πF lamL - pF lamL) / lamL)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (B⁻¹ * (1 - B⁻¹) * meanM M * mean T)) := by
    have hrow : ∀ lamL (h : 0 < lamL),
        (πF lamL - pF lamL) / lamL =
        ∑' m : ℕ, M.pmf m * ((πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) / lamL) := by
      intro lamL h
      have hs := hπF_spec lamL h
      have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (by positivity)
      have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T h
      have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
        laplace_anti T (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) h.le)
      have hPs : Summable (fun m : ℕ => M.pmf m * Pf (U (laplace T) lamL) m (πF lamL)) :=
        Summable.of_nonneg_of_le (fun m => mul_nonneg (M.nonneg m) (Pf_nonneg hu hu1 hanti m hs.1.1.le))
          (fun m => by
            have := Pf_le_one hu hu1 hanti m hs.1.1.le hs.1.2.le; have := M.nonneg m; nlinarith) M.summable_pmf
      have hsub : πF lamL - pF lamL = ∑' m : ℕ, M.pmf m * (πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) := by
        change πF lamL - ∑' m : ℕ, M.pmf m * (1 - infectedFrac (m + 1) (laplace T) lamL (πF lamL)) = _
        have heq1 : (∑' m : ℕ, M.pmf m * (1 - infectedFrac (m + 1) (laplace T) lamL (πF lamL))) =
            ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m (πF lamL) :=
          tsum_congr fun m => by rw [infectedFrac_eq _ _ _ m (laplace_zero T), sub_sub_cancel]; rfl
        rw [heq1]
        have hpi : πF lamL = ∑' m : ℕ, M.pmf m * πF lamL := by rw [tsum_mul_right, M.sum_one, one_mul]
        calc πF lamL - ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m (πF lamL)
            = (∑' m : ℕ, M.pmf m * πF lamL) - ∑' m : ℕ, M.pmf m * Pf (U (laplace T) lamL) m (πF lamL) := by rw [← hpi]
          _ = ∑' m : ℕ, (M.pmf m * πF lamL - M.pmf m * Pf (U (laplace T) lamL) m (πF lamL)) :=
              ((M.summable_pmf.mul_right (πF lamL)).tsum_sub hPs).symm
          _ = ∑' m : ℕ, M.pmf m * (πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) :=
              tsum_congr fun m => by ring
      rw [hsub, ← tsum_div_const]; exact tsum_congr fun m => by ring
    have hlim : Tendsto (fun lamL => ∑' m : ℕ, M.pmf m * ((πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) / lamL))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' m : ℕ, M.pmf m * (B⁻¹ * (1 - B⁻¹) * (m : ℝ) * mean T))) := by
      refine tendsto_tsum_of_dominated_convergence (M.summable_mean.mul_right (mean T)) ?_ ?_
      · intro m
        cases m with
        | zero =>
          have hez : (fun lamL : ℝ => M.pmf 0 * ((πF lamL - Pf (U (laplace T) lamL) 0 (πF lamL)) / lamL)) = fun _ => 0 := by
            ext lamL; simp [Pf, w, G_zero]
          rw [hez]; simp only [Nat.cast_zero, zero_mul, mul_zero]; exact tendsto_const_nhds
        | succ m =>
          have hclean : ∀ lamL (h : 0 < lamL),
              (πF lamL - Pf (U (laplace T) lamL) (m + 1) (πF lamL)) / lamL =
              ((m + 1 : ℕ) : ℝ) * (εF lamL / lamL) * (U (laplace T) lamL 1) ^ m * (πF lamL - πF lamL ^ 2) +
              (∑ j ∈ Ico 2 (m + 2), w (U (laplace T) lamL) (m + 1) j * (πF lamL - πF lamL ^ (j + 1))) / lamL := by
            intro lamL _
            have hwsum := w_sum (U (laplace T) lamL) (m + 1)
            have hsp : ∀ f : ℕ → ℝ, ∑ j ∈ range (m + 2), f j = f 0 + f 1 + ∑ j ∈ Ico 2 (m + 2), f j := by
              intro f; rw [sum_range_succ', sum_range_succ']
              have : ∑ k ∈ range m, f (k + 2) = ∑ j ∈ Ico 2 (m + 2), f j := by
                rw [sum_Ico_eq_sum_range]; exact sum_congr (by simp) fun k _ => by congr 1; omega
              rw [this]; ring
            have h1sub : πF lamL - Pf (U (laplace T) lamL) (m + 1) (πF lamL) =
                ∑ j ∈ range (m + 2), w (U (laplace T) lamL) (m + 1) j * (πF lamL - πF lamL ^ (j + 1)) := by
              have hpi : πF lamL = ∑ j ∈ range (m + 2), w (U (laplace T) lamL) (m + 1) j * πF lamL := by
                rw [← sum_mul, hwsum, one_mul]
              calc πF lamL - Pf (U (laplace T) lamL) (m + 1) (πF lamL)
                  = (∑ j ∈ range (m + 2), w (U (laplace T) lamL) (m + 1) j * πF lamL) -
                    ∑ j ∈ range (m + 2), w (U (laplace T) lamL) (m + 1) j * πF lamL ^ (j + 1) := by
                    rw [← hpi]; rfl
                _ = ∑ j ∈ range (m + 2), w (U (laplace T) lamL) (m + 1) j * (πF lamL - πF lamL ^ (j + 1)) := by
                    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
            rw [h1sub, hsp]
            have hw1 : w (U (laplace T) lamL) (m + 1) 1 = ((m + 1 : ℕ) : ℝ) * εF lamL * (U (laplace T) lamL 1) ^ m := by
              rw [w, G_one_eq]; simp [εF, U, Nat.choose_one_right]; ring
            simp only [pow_one, sub_self, mul_zero, zero_add, hw1]
            ring
          have hu1_lim : Tendsto (fun lamL : ℝ => U (laplace T) lamL 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            have := (tendsto_one_sub_laplace_div T 2).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
            rw [mul_zero] at this
            have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (this.congr' (by
              filter_upwards [self_mem_nhdsWithin] with lamL hlam
              have hlp : 0 < lamL := hlam
              exact div_mul_cancel₀ _ hlp.ne'))
            simpa [U] using h2
          have hterm1 : Tendsto (fun lamL => ((m + 1 : ℕ) : ℝ) * (εF lamL / lamL) *
              (U (laplace T) lamL 1) ^ m * (πF lamL - πF lamL ^ 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (B⁻¹ * (1 - B⁻¹) * ((m + 1 : ℕ) : ℝ) * mean T)) := by
            have := (((hε_lim.const_mul ((m + 1 : ℕ) : ℝ)).mul (hu1_lim.pow m)).mul (hπ_lim.sub (hπ_lim.pow 2)))
            refine this.trans_eq ?_; ring
          have hterm2 : Tendsto (fun lamL => (∑ j ∈ Ico 2 (m + 2),
              w (U (laplace T) lamL) (m + 1) j * (πF lamL - πF lamL ^ (j + 1))) / lamL)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (show Tendsto (fun lamL => (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * (mean T) ^ 2 * lamL)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
                have h := (tendsto_nhdsWithin_of_tendsto_nhds (f := id) (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)) tendsto_id).const_mul
                  ((3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * (mean T) ^ 2)
                rw [mul_zero] at h
                exact h.congr fun x => by dsimp only [id_eq]) ?_ ?_
            · filter_upwards [self_mem_nhdsWithin] with lamL hlam
              have hlp : 0 < lamL := hlam
              have hs := hπF_spec lamL hlp
              have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
              have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
              have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
                laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
              refine div_nonneg (sum_nonneg fun j hj => mul_nonneg (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_Ico.mp hj).2)).le ?_) hlp.le
              have hp : πF lamL ^ (j + 1) ≤ πF lamL ^ 1 := pow_le_pow_of_le_one hs.1.1.le hs.1.2.le (Nat.succ_pos j)
              rw [pow_one] at hp; linarith
            · filter_upwards [self_mem_nhdsWithin] with lamL hlam
              have hlp : 0 < lamL := hlam
              have hs := hπF_spec lamL hlp
              have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
              have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
              have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
                laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
              have hε1 : U (laplace T) lamL 0 - U (laplace T) lamL 1 ≤ εF lamL := by
                have h2 := one_sub_laplace_mul_le T 2 hlp.le
                have hu0e : U (laplace T) lamL 0 = laplace T lamL := by simp [U]
                have hu1e : U (laplace T) lamL 1 = laplace T (2 * lamL) := by simp [U]
                rw [hu0e, hu1e]; simp only [Nat.cast_ofNat] at h2; dsimp [εF]; linarith
              have htl := tail_w_le hu hu1 hanti (show 1 - U (laplace T) lamL 0 ≤ εF lamL by
                have hu0e : U (laplace T) lamL 0 = laplace T lamL := by simp [U]
                rw [hu0e]) hε1 (m + 1)
              have hsum_le : ∑ j ∈ Ico 2 (m + 2), w (U (laplace T) lamL) (m + 1) j * (πF lamL - πF lamL ^ (j + 1)) ≤
                  ∑ j ∈ Ico 2 (m + 2), w (U (laplace T) lamL) (m + 1) j :=
                sum_le_sum fun j hj => by
                  have hw := (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_Ico.mp hj).2)).le
                  have h1 : πF lamL - πF lamL ^ (j + 1) ≤ 1 := by linarith [hs.1.2, pow_nonneg hs.1.1.le (j + 1)]
                  exact mul_le_of_le_one_right hw h1
              rw [div_le_iff₀ hlp]
              have hεb := hε_le lamL hlp
              have hεnn : 0 ≤ εF lamL := by dsimp [εF]; linarith [laplace_lt_one T hlp]
              calc _ ≤ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * εF lamL ^ 2 := hsum_le.trans htl
                _ = (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * εF lamL ^ 2 := by push_cast; ring
                _ ≤ (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * (lamL * mean T) ^ 2 := by gcongr
                _ = (3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) * mean T ^ 2 * lamL * lamL := by ring
          have htot : Tendsto _ _ _ := hterm1.add hterm2
          rw [add_zero] at htot
          exact (htot.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hclean lamL hlam).symm)).const_mul (M.pmf (m + 1))
      · filter_upwards [self_mem_nhdsWithin] with lamL hlam m
        have hlp : 0 < lamL := hlam
        have hs := hπF_spec lamL hlp
        have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
        have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
        have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
          laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
        have hnn : 0 ≤ πF lamL - Pf (U (laplace T) lamL) m (πF lamL) := by
          have hpi : πF lamL = ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL := by
            rw [← sum_mul, w_sum, one_mul]
          calc (0 : ℝ) ≤ ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * (πF lamL - πF lamL ^ (j + 1)) :=
                sum_nonneg fun j hj => mul_nonneg (w_pos hu hu1 hanti (Nat.le_of_lt_succ (mem_range.mp hj))).le (by
                  have hp : πF lamL ^ (j + 1) ≤ πF lamL ^ 1 := pow_le_pow_of_le_one hs.1.1.le hs.1.2.le (Nat.succ_pos j)
                  rw [pow_one] at hp; linarith)
            _ = (∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL) -
                ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL ^ (j + 1) := by
                rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
            _ = πF lamL - Pf (U (laplace T) lamL) m (πF lamL) := by rw [← hpi]; rfl
        have hub : πF lamL - Pf (U (laplace T) lamL) m (πF lamL) ≤ (m : ℝ) * εF lamL := by
          have hpi : πF lamL = ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL := by
            rw [← sum_mul, w_sum, one_mul]
          have hdiff : πF lamL - Pf (U (laplace T) lamL) m (πF lamL) =
              ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * (πF lamL - πF lamL ^ (j + 1)) := by
            calc πF lamL - Pf (U (laplace T) lamL) m (πF lamL)
                = (∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL) -
                  ∑ j ∈ range (m + 1), w (U (laplace T) lamL) m j * πF lamL ^ (j + 1) := by
                  rw [← hpi]; rfl
              _ = _ := by rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
          rw [hdiff, sum_range_succ']
          simp only [zero_add, pow_one, sub_self, mul_zero, add_zero]
          calc ∑ k ∈ range m, w (U (laplace T) lamL) m (k + 1) * (πF lamL - πF lamL ^ (k + 1 + 1))
              ≤ ∑ k ∈ range m, w (U (laplace T) lamL) m (k + 1) :=
                sum_le_sum fun k hk => by
                  have hw := (w_pos hu hu1 hanti (Nat.succ_le_of_lt (mem_range.mp hk))).le
                  have h1 : πF lamL - πF lamL ^ (k + 1 + 1) ≤ 1 := by linarith [hs.1.2, pow_nonneg hs.1.1.le (k + 1 + 1)]
                  exact mul_le_of_le_one_right hw h1
            _ = 1 - (U (laplace T) lamL 0) ^ m := by
                have hs' := w_sum (U (laplace T) lamL) m
                rw [sum_range_succ'] at hs'
                have hw0 : w (U (laplace T) lamL) m 0 = (U (laplace T) lamL 0) ^ m := by simp [w, G_zero]
                rw [hw0] at hs'; linarith
            _ ≤ (m : ℝ) * εF lamL := by
                have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -εF lamL by dsimp [εF]; linarith [laplace_pos T hlp.le]) m
                have e : 1 + -εF lamL = U (laplace T) lamL 0 := by dsimp [εF, U]; ring
                rw [e] at h
                linarith
        rw [Real.norm_of_nonneg (mul_nonneg (M.nonneg m) (div_nonneg hnn hlam.le))]
        have h1 : (πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) / lamL ≤ (m : ℝ) * mean T := by
          rw [div_le_iff₀ hlam]
          calc _ ≤ (m : ℝ) * εF lamL := hub
            _ ≤ (m : ℝ) * (lamL * mean T) := mul_le_mul_of_nonneg_left (hε_le lamL hlam) (Nat.cast_nonneg m)
            _ = (m : ℝ) * mean T * lamL := by ring
        calc M.pmf m * ((πF lamL - Pf (U (laplace T) lamL) m (πF lamL)) / lamL)
            ≤ M.pmf m * ((m : ℝ) * mean T) := mul_le_mul_of_nonneg_left h1 (M.nonneg m)
          _ = (m : ℝ) * M.pmf m * mean T := by ring
    have heq_lim : (∑' m : ℕ, M.pmf m * (B⁻¹ * (1 - B⁻¹) * (m : ℝ) * mean T)) =
        B⁻¹ * (1 - B⁻¹) * meanM M * mean T := by
      unfold meanM
      have : (fun m : ℕ => M.pmf m * (B⁻¹ * (1 - B⁻¹) * (m : ℝ) * mean T)) =
          fun m : ℕ => (B⁻¹ * (1 - B⁻¹) * mean T) * ((m : ℝ) * M.pmf m) := by ext m; ring
      rw [this, tsum_mul_left]; ring
    rw [heq_lim] at hlim
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hrow lamL hlam).symm)
  have hp_lim : Tendsto pF (nhdsWithin 0 (Set.Ioi 0)) (nhds B⁻¹) := by
    have h1 := hp_sub_lim.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at h1
    have h2 := hπ_lim.sub (h1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lamL hlam
      have hlp : 0 < lamL := hlam
      exact div_mul_cancel₀ _ hlp.ne'))
    simpa [sub_zero] using h2
  -- Limit of `(mixedD 1 - mixedU 1) / lamL^2`
  have hD1U1_lim : Tendsto (fun lamL =>
      (mixedD M (U (laplace T) lamL) (πF lamL) 1 - mixedU M (U (laplace T) lamL) (pF lamL) 1) / lamL ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (mean T) ^ 2 * B⁻¹ ^ 2 * (1 - B⁻¹) * (meanM M - varM M))) := by
    have hfact_eq : ∀ lamL (h : 0 < lamL),
        (mixedD M (U (laplace T) lamL) (πF lamL) 1 - mixedU M (U (laplace T) lamL) (pF lamL) 1) / lamL ^ 2 =
        (εF lamL / lamL) *
          (((πF lamL + pF lamL) * ((πF lamL - pF lamL) / lamL)) * pgfDeriv M 1 (U (laplace T) lamL 1) -
            pF lamL ^ 2 * ((pgfDeriv M 1 (1 - pF lamL + pF lamL * U (laplace T) lamL 1) -
              pgfDeriv M 1 (U (laplace T) lamL 1)) / lamL)) := by
      intro lamL h
      simp only [mixedD, mixedU, G_one_eq, show (1 : ℕ) + 1 = 2 by norm_num]
      have he : εF lamL = 1 - laplace T lamL := rfl
      have : U (laplace T) lamL 0 = laplace T lamL := by simp [U]
      rw [this, ← he]
      field_simp [h.ne']; ring
    have hf1_lim : Tendsto (fun lamL => pgfDeriv M 1 (U (laplace T) lamL 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (meanM M)) := by
      have hbound : Summable (fun j : ℕ => M.pmf (j + 1) * ((j + 1).choose 1 : ℝ)) :=
        ((summable_nat_add_iff 1).mpr M.summable_mean).congr fun j => by simp [mul_comm]
      have hdom : Tendsto (fun lamL => ∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) * (U (laplace T) lamL 1) ^ j)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ))) := by
        refine tendsto_tsum_of_dominated_convergence hbound ?_ ?_
        · intro j
          have hu1_lim : Tendsto (fun lamL : ℝ => U (laplace T) lamL 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            have := (tendsto_one_sub_laplace_div T 2).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
            rw [mul_zero] at this
            have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (this.congr' (by
              filter_upwards [self_mem_nhdsWithin] with lamL hlam
              have hlp : 0 < lamL := hlam
              exact div_mul_cancel₀ _ hlp.ne'))
            rw [sub_zero] at h2
            exact h2.congr fun lamL => by simp [U]
          simpa using (hu1_lim.pow j).const_mul (M.pmf (j + 1) * ((j + 1).choose 1 : ℝ))
        · filter_upwards [self_mem_nhdsWithin] with lamL hlam j
          have hlp : 0 < lamL := hlam
          have hu : 0 ≤ U (laplace T) lamL 1 := (laplace_pos T (mul_nonneg (by norm_num) hlp.le)).le
          have hu1 : U (laplace T) lamL 1 ≤ 1 := (laplace_lt_one T (by positivity)).le
          rw [Real.norm_of_nonneg (by have := M.nonneg (j + 1); positivity)]
          have hpow : (U (laplace T) lamL 1) ^ j ≤ 1 := pow_le_one₀ hu hu1
          have hnn : 0 ≤ M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) := by have := M.nonneg (j + 1); positivity
          nlinarith
      have hval : (∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ)) = meanM M := by
        unfold meanM
        rw [← M.summable_mean.sum_add_tsum_nat_add 1]
        simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, zero_add]
        exact tsum_congr fun j => by simp [Nat.choose_one_right, mul_comm]
      rw [hval] at hdom; exact hdom
    have hf1_diff_lim : Tendsto (fun lamL =>
        (pgfDeriv M 1 (1 - pF lamL + pF lamL * U (laplace T) lamL 1) -
          pgfDeriv M 1 (U (laplace T) lamL 1)) / lamL)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (1 - B⁻¹) * factM2 M * mean T)) := by
      have hu1_lim : Tendsto (fun lamL : ℝ => U (laplace T) lamL 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := (tendsto_one_sub_laplace_div T 2).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rw [mul_zero] at this
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (this.congr' (by
          filter_upwards [self_mem_nhdsWithin] with lamL hlam
          have hlp : 0 < lamL := hlam
          exact div_mul_cancel₀ _ hlp.ne'))
        rw [sub_zero] at h2
        exact h2.congr fun lamL => by simp [U]
      have hv1_lim : Tendsto (fun lamL : ℝ => 1 - pF lamL + pF lamL * U (laplace T) lamL 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).add (hp_lim.mul hu1_lim)
        refine this.trans_eq ?_; ring
      have hΔ_lim : Tendsto (fun lamL => ((1 - pF lamL + pF lamL * U (laplace T) lamL 1) - U (laplace T) lamL 1) / lamL)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (1 - B⁻¹) * mean T)) := by
        have he : ∀ lamL, ((1 - pF lamL + pF lamL * U (laplace T) lamL 1) - U (laplace T) lamL 1) / lamL =
            (1 - pF lamL) * ((1 - laplace T (2 * lamL)) / lamL) := fun lamL => by
          simp [U]; ring
        simp_rw [he]
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).mul (tendsto_one_sub_laplace_div T 2)
        refine this.trans_eq ?_; push_cast; ring
      have hpgfs : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          Summable (fun j : ℕ => M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) * x ^ j) := fun x hx =>
        Summable.of_nonneg_of_le (fun j => by have := M.nonneg (j + 1); have := hx.1; positivity)
          (fun j => by
            have hpow : x ^ j ≤ 1 := pow_le_one₀ hx.1 hx.2
            have hnn : 0 ≤ M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) := by have := M.nonneg (j + 1); positivity
            exact mul_le_of_le_one_right hnn hpow) ((summable_nat_add_iff 1).mpr M.summable_mean |>.congr fun j => by simp [mul_comm])
      have hrow : ∀ lamL (h : 0 < lamL),
          (pgfDeriv M 1 (1 - pF lamL + pF lamL * U (laplace T) lamL 1) -
            pgfDeriv M 1 (U (laplace T) lamL 1)) / lamL =
          ∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) *
            (((1 - pF lamL + pF lamL * U (laplace T) lamL 1) ^ j - (U (laplace T) lamL 1) ^ j) / lamL) := by
        intro lamL h
        have hs := hπF_spec lamL h
        have hu0 : 0 ≤ U (laplace T) lamL 1 := (laplace_pos T (mul_nonneg (by norm_num) h.le)).le
        have hu1 : U (laplace T) lamL 1 ≤ 1 := (laplace_lt_one T (mul_pos (by norm_num) h)).le
        have hv0 : 0 ≤ 1 - pF lamL + pF lamL * U (laplace T) lamL 1 := by
          have := hs.1.2; nlinarith [hs.2.2.1, hs.2.2.2]
        have hv1 : 1 - pF lamL + pF lamL * U (laplace T) lamL 1 ≤ 1 := by
          nlinarith [hs.2.2.1]
        unfold pgfDeriv
        rw [← (hpgfs _ ⟨hv0, hv1⟩).tsum_sub (hpgfs _ ⟨hu0, hu1⟩), ← tsum_div_const]
        exact tsum_congr fun j => by ring
      have hbound_f : Summable (fun j : ℕ => M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) * ((j : ℝ) * (2 * mean T))) :=
        (((summable_nat_add_iff 1).mpr hfact_s).mul_right (2 * mean T)).congr fun j => by
          rw [Nat.choose_one_right]; push_cast; ring
      have hlim : Tendsto (fun lamL => ∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) *
            (((1 - pF lamL + pF lamL * U (laplace T) lamL 1) ^ j - (U (laplace T) lamL 1) ^ j) / lamL))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) * ((j : ℝ) * (2 * (1 - B⁻¹) * mean T)))) := by
        refine tendsto_tsum_of_dominated_convergence hbound_f ?_ ?_
        · intro j
          have hgeom : ∀ a b : ℝ, a ^ j - b ^ j = (a - b) * ∑ i ∈ range j, a ^ i * b ^ (j - 1 - i) := by
            intro a b
            have := geom_sum₂_mul a b j
            linarith
          have hlim_j := hΔ_lim.mul (tendsto_finsetSum (range j) fun i _ =>
            (hv1_lim.pow i).mul (hu1_lim.pow (j - 1 - i)))
          have hval_j : (2 * (1 - B⁻¹) * mean T) * ∑ _i ∈ range j, (1 : ℝ) ^ _i * (1 : ℝ) ^ (j - 1 - _i) =
              (j : ℝ) * (2 * (1 - B⁻¹) * mean T) := by simp [mul_comm]
          rw [hval_j] at hlim_j
          exact (hlim_j.congr fun lamL => by
            rw [hgeom (1 - pF lamL + pF lamL * U (laplace T) lamL 1) (U (laplace T) lamL 1)]; ring).const_mul _
        · filter_upwards [self_mem_nhdsWithin] with lamL hlam j
          have hlp : 0 < lamL := hlam
          have hs := hπF_spec lamL hlp
          have hu0 : 0 ≤ U (laplace T) lamL 1 := (laplace_pos T (mul_nonneg (by norm_num) hlp.le)).le
          have hu1 : U (laplace T) lamL 1 ≤ 1 := (laplace_lt_one T (mul_pos (by norm_num) hlp)).le
          have hv_ge : U (laplace T) lamL 1 ≤ 1 - pF lamL + pF lamL * U (laplace T) lamL 1 := by
            have := hs.1.2; nlinarith [hs.2.2.2]
          have hv_le : 1 - pF lamL + pF lamL * U (laplace T) lamL 1 ≤ 1 := by
            nlinarith [hs.2.2.1]
          have hnn : 0 ≤ (1 - pF lamL + pF lamL * U (laplace T) lamL 1) ^ j - (U (laplace T) lamL 1) ^ j :=
            sub_nonneg.mpr (pow_le_pow_left₀ hu0 hv_ge j)
          rw [Real.norm_of_nonneg (mul_nonneg (by have := M.nonneg (j + 1); positivity) (div_nonneg hnn hlp.le))]
          have hdiff := pow_sub_pow_le_mul_sub j hu0 hv_ge hv_le
          have hgap : (1 - pF lamL + pF lamL * U (laplace T) lamL 1) - U (laplace T) lamL 1 ≤ 2 * lamL * mean T := by
            have hu1e : U (laplace T) lamL 1 = laplace T (2 * lamL) := by simp [U]
            have he : (1 - pF lamL + pF lamL * U (laplace T) lamL 1) - U (laplace T) lamL 1 =
                (1 - pF lamL) * (1 - laplace T (2 * lamL)) := by rw [hu1e]; ring
            rw [he]
            have h1 := one_sub_laplace_le_mul_mean T (show (0 : ℝ) ≤ 2 * lamL by linarith)
            have h2 : 1 - pF lamL ≤ 1 := by linarith [hs.2.2.1]
            have h3 : 0 ≤ 1 - laplace T (2 * lamL) := by linarith [laplace_lt_one T (show (0 : ℝ) < 2 * lamL by linarith)]
            calc (1 - pF lamL) * (1 - laplace T (2 * lamL))
                ≤ 1 * (1 - laplace T (2 * lamL)) := mul_le_mul_of_nonneg_right h2 h3
              _ = 1 - laplace T (2 * lamL) := one_mul _
              _ ≤ 2 * lamL * mean T := h1
          have hquot : ((1 - pF lamL + pF lamL * U (laplace T) lamL 1) ^ j - (U (laplace T) lamL 1) ^ j) / lamL ≤
              (j : ℝ) * (2 * mean T) := by
            rw [div_le_iff₀ hlp]
            calc _ ≤ (j : ℝ) * ((1 - pF lamL + pF lamL * U (laplace T) lamL 1) - U (laplace T) lamL 1) := hdiff
              _ ≤ (j : ℝ) * (2 * lamL * mean T) := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg j)
              _ = (j : ℝ) * (2 * mean T) * lamL := by ring
          have hcoeff : 0 ≤ M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) := by have := M.nonneg (j + 1); positivity
          exact mul_le_mul_of_nonneg_left hquot hcoeff
      have hval : (∑' j : ℕ, M.pmf (j + 1) * ((j + 1).choose 1 : ℝ) * ((j : ℝ) * (2 * (1 - B⁻¹) * mean T))) =
          2 * (1 - B⁻¹) * factM2 M * mean T := by
        unfold factM2
        rw [← hfact_s.sum_add_tsum_nat_add 1]
        simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, zero_add]
        rw [show (2 * (1 - B⁻¹) * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * M.pmf (j + 1)) * mean T) =
          (2 * (1 - B⁻¹) * mean T) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * M.pmf (j + 1) by ring,
          ← tsum_mul_left]
        exact tsum_congr fun j => by simp [Nat.choose_one_right]; ring
      rw [hval] at hlim
      exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hrow lamL hlam).symm)
    have hcomb := hε_lim.mul ((((hπ_lim.add hp_lim).mul hp_sub_lim).mul hf1_lim).sub ((hp_lim.pow 2).mul hf1_diff_lim))
    have hval : mean T * ((B⁻¹ + B⁻¹) * (B⁻¹ * (1 - B⁻¹) * meanM M * mean T) * meanM M -
        B⁻¹ ^ 2 * (2 * (1 - B⁻¹) * factM2 M * mean T)) =
        2 * mean T ^ 2 * B⁻¹ ^ 2 * (1 - B⁻¹) * (meanM M - varM M) := by
      rw [meanM_sub_varM M h2]; ring
    rw [hval] at hcomb
    exact hcomb.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hfact_eq lamL hlam).symm)
  -- Limit of the tail `∑' m, M.pmf m * ∑ j ∈ Ico 2 (m + 1), j * (w * π^(j+1) - vw) / lamL^2 → 0`
  have htail_lim : Tendsto (fun lamL =>
      (∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1),
        (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
          vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum_div : ∀ lamL (h : 0 < lamL),
        (∑' m : ℕ, M.pmf m * ∑ j ∈ Ico 2 (m + 1),
          (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
            vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2 =
        ∑' m : ℕ, M.pmf m * ((∑ j ∈ Ico 2 (m + 1),
          (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
            vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2) := by
      intro lamL _
      rw [← tsum_div_const]; exact tsum_congr fun m => by ring
    have hdom : Tendsto (fun lamL => ∑' m : ℕ, M.pmf m * ((∑ j ∈ Ico 2 (m + 1),
          (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
            vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' _m : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (h3.mul_right (3 * mean T ^ 2)) ?_ ?_
      · intro m
        have hfin : Tendsto (fun lamL => (∑ j ∈ Ico 2 (m + 1),
            (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
              vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          rw [show (0 : ℝ) = ∑ _j ∈ Ico 2 (m + 1), (0 : ℝ) by simp]
          have hrew : ∀ lamL, (∑ j ∈ Ico 2 (m + 1),
              (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
                vw (U (laplace T) lamL) m (1 - pF lamL) j)) / lamL ^ 2 =
              ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * ((m.choose j : ℝ) * (G (U (laplace T) lamL) j 1 / lamL ^ 2) *
                ((U (laplace T) lamL j) ^ (m - j) * (πF lamL) ^ (j + 1) -
                  (1 - pF lamL + pF lamL * U (laplace T) lamL j) ^ (m - j) * (pF lamL) ^ (j + 1))) := by
            intro lamL; rw [sum_div]; refine sum_congr rfl fun j _ => ?_
            simp only [w, vw, sub_sub_cancel]; ring
          simp_rw [hrew]
          refine tendsto_finsetSum _ fun j hj => ?_
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          have huj : Tendsto (fun lamL : ℝ => U (laplace T) lamL j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            have := (tendsto_one_sub_laplace_div T (j + 1)).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
            rw [mul_zero] at this
            have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (this.congr' (by
              filter_upwards [self_mem_nhdsWithin] with lamL hlam
              have hlp : 0 < lamL := hlam
              exact div_mul_cancel₀ _ hlp.ne'))
            rw [sub_zero] at h2
            exact h2.congr fun lamL => by simp [U]
          have hvj : Tendsto (fun lamL : ℝ => 1 - pF lamL + pF lamL * U (laplace T) lamL j)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).add (hp_lim.mul huj); exact this.trans_eq (by ring)
          have hbr_zero : Tendsto (fun lamL =>
              (U (laplace T) lamL j) ^ (m - j) * (πF lamL) ^ (j + 1) -
              (1 - pF lamL + pF lamL * U (laplace T) lamL j) ^ (m - j) * (pF lamL) ^ (j + 1))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have := ((huj.pow (m - j)).mul (hπ_lim.pow (j + 1))).sub ((hvj.pow (m - j)).mul (hp_lim.pow (j + 1)))
            exact this.trans_eq (by ring)
          have hG_bdd : ∀ᶠ lamL in nhdsWithin 0 (Set.Ioi 0),
              0 ≤ G (U (laplace T) lamL) j 1 / lamL ^ 2 ∧
              G (U (laplace T) lamL) j 1 / lamL ^ 2 ≤
                (j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j * (1 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with lamL hlam hlt1
            have hlp : 0 < lamL := hlam
            have hanti : Antitone (U (laplace T) lamL) := fun a b hab =>
              laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) hlp.le)
            have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
            have hle1 : ∀ k, U (laplace T) lamL k ≤ 1 := fun k => (laplace_lt_one T (mul_pos (by exact_mod_cast Nat.succ_pos k) hlp)).le
            refine ⟨div_nonneg (G_pos j _ hanti 1 hu1).le (sq_nonneg _), ?_⟩
            rw [div_le_iff₀ (sq_pos_of_pos hlp)]
            calc G (U (laplace T) lamL) j 1
                ≤ (j.factorial : ℝ) * ∏ k ∈ range j, (1 - U (laplace T) lamL k) :=
                  G_le_factorial_prod j _ hanti hle1
              _ ≤ (j.factorial : ℝ) * ∏ _k ∈ range j, ((j : ℝ) * lamL * mean T) := by
                  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun k _ => by linarith [hle1 k]) fun k hk => ?_) (by positivity)
                  calc 1 - U (laplace T) lamL k
                      ≤ (((k + 1 : ℕ) : ℝ) * lamL) * mean T := one_sub_laplace_le_mul_mean T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
                    _ ≤ (j : ℝ) * lamL * mean T := by
                        have hkj : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by have := mem_range.mp hk; omega : k + 1 ≤ j)
                        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkj hlp.le) T.mean_pos.le
              _ = (j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j * lamL ^ j := by
                  rw [prod_const, card_range, mul_pow, mul_pow]; ring
              _ ≤ (j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j * 1 * lamL ^ 2 := by
                  have hpw : lamL ^ j ≤ lamL ^ 2 := pow_le_pow_of_le_one hlp.le hlt1.2.le hj2
                  have hc : 0 ≤ (j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j :=
                    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) T.mean_pos.le) _)
                  calc _ ≤ (j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j * lamL ^ 2 := mul_le_mul_of_nonneg_left hpw hc
                    _ = _ := by ring
          have hG_prod : Tendsto (fun lamL => (G (U (laplace T) lamL) j 1 / lamL ^ 2) *
              ((U (laplace T) lamL j) ^ (m - j) * (πF lamL) ^ (j + 1) -
                (1 - pF lamL + pF lamL * U (laplace T) lamL j) ^ (m - j) * (pF lamL) ^ (j + 1)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (show Tendsto (fun lamL => ((j.factorial : ℝ) * ((j : ℝ) * mean T) ^ j) *
                  ‖(U (laplace T) lamL j) ^ (m - j) * (πF lamL) ^ (j + 1) -
                    (1 - pF lamL + pF lamL * U (laplace T) lamL j) ^ (m - j) * (pF lamL) ^ (j + 1)‖)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
                simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hbr_zero).const_mul _)
              (Eventually.of_forall fun _ => norm_nonneg _) ?_
            filter_upwards [hG_bdd] with lamL hGb
            rw [norm_mul, Real.norm_of_nonneg hGb.1]
            exact mul_le_mul_of_nonneg_right (by linarith [hGb.2]) (norm_nonneg _)
          simpa [mul_assoc] using (hG_prod.const_mul (m.choose j : ℝ)).const_mul (j : ℝ)
        simpa using hfin.const_mul (M.pmf m)
      · filter_upwards [self_mem_nhdsWithin] with lamL hlam m
        have hlp : 0 < lamL := hlam
        have hs := hπF_spec lamL hlp
        have hu : ∀ j, 0 < U (laplace T) lamL j := fun j => laplace_pos T (mul_nonneg (Nat.cast_nonneg _) hlp.le)
        have hu1 : U (laplace T) lamL 0 < 1 := by simpa [U] using laplace_lt_one T hlp
        have hanti : Antitone (U (laplace T) lamL) := fun i j hij =>
          laplace_anti T (mul_nonneg (Nat.cast_nonneg _) hlp.le) (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hlp.le)
        have hε1 : U (laplace T) lamL 0 - U (laplace T) lamL 1 ≤ εF lamL := by
          have h2 := one_sub_laplace_mul_le T 2 hlp.le
          have hu0e : U (laplace T) lamL 0 = laplace T lamL := by simp [U]
          have hu1e : U (laplace T) lamL 1 = laplace T (2 * lamL) := by simp [U]
          rw [hu0e, hu1e]; simp only [Nat.cast_ofNat] at h2; dsimp [εF]; linarith
        have htl_u := tail_w_le hu hu1 hanti (show 1 - U (laplace T) lamL 0 ≤ εF lamL by
          have hu0e : U (laplace T) lamL 0 = laplace T lamL := by simp [U]
          rw [hu0e]) hε1 m
        let v : ℕ → ℝ := fun j => 1 - pF lamL + pF lamL * U (laplace T) lamL j
        have hv : ∀ j, 0 < v j := fun j => add_pos_of_nonneg_of_pos (by linarith [hs.2.2.2, hs.1.2]) (mul_pos hs.2.2.1 (hu j))
        have hv1 : v 0 < 1 := by dsimp [v]; nlinarith [hs.2.2.1, hu1]
        have hvanti : Antitone v := fun i j hij => by dsimp [v]; nlinarith [hs.2.2.1, hanti hij]
        have hp1 : pF lamL < 1 := hs.2.2.2.trans hs.1.2
        have hεnn : 0 ≤ εF lamL := by dsimp [εF]; linarith [laplace_lt_one T hlp]
        have htl_v := tail_w_le hv hv1 hvanti
          (show 1 - v 0 ≤ εF lamL by
            have he : 1 - v 0 = pF lamL * εF lamL := by dsimp [v, εF, U]; ring
            rw [he]; exact mul_le_of_le_one_left hεnn hp1.le)
          (show v 0 - v 1 ≤ εF lamL by
            have he : v 0 - v 1 = pF lamL * (U (laplace T) lamL 0 - U (laplace T) lamL 1) := by dsimp [v]; ring
            rw [he]
            calc pF lamL * (U (laplace T) lamL 0 - U (laplace T) lamL 1)
                ≤ 1 * εF lamL := mul_le_mul hp1.le hε1 (by linarith [hanti (Nat.zero_le 1)]) zero_le_one
              _ = εF lamL := one_mul _) m
        have hsumD_le : ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1)) ≤
            (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by
          calc _ ≤ ∑ j ∈ Ico 2 (m + 1), (m : ℝ) * w (U (laplace T) lamL) m j :=
                sum_le_sum fun j hj => by
                  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_Ico.mp hj).2
                  have hw := (w_pos hu hu1 hanti hjm).le
                  have hp : (πF lamL) ^ (j + 1) ≤ 1 := pow_le_one₀ hs.1.1.le hs.1.2.le
                  have hjr : (j : ℝ) ≤ m := by exact_mod_cast hjm
                  calc (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1))
                      ≤ (j : ℝ) * w (U (laplace T) lamL) m j :=
                        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw hp) (Nat.cast_nonneg j)
                    _ ≤ (m : ℝ) * w (U (laplace T) lamL) m j := mul_le_mul_of_nonneg_right hjr hw
            _ = (m : ℝ) * ∑ j ∈ Ico 2 (m + 1), w (U (laplace T) lamL) m j := (mul_sum ..).symm
            _ ≤ (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * εF lamL ^ 2) :=
                mul_le_mul_of_nonneg_left htl_u (Nat.cast_nonneg m)
            _ ≤ (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by
                have hεsq : 0 ≤ εF lamL ^ 2 := sq_nonneg _
                have hmc : (m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) ≤ (m : ℝ) ^ 3 := by
                  have hsub : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
                  calc (m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))
                      ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ)) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg m)) (Nat.cast_nonneg m)
                    _ = (m : ℝ) ^ 3 := by ring
                calc (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * εF lamL ^ 2)
                    = (3 / 2 : ℝ) * εF lamL ^ 2 * ((m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) := by ring
                  _ ≤ (3 / 2 : ℝ) * εF lamL ^ 2 * (m : ℝ) ^ 3 :=
                      mul_le_mul_of_nonneg_left hmc (by positivity)
                  _ = (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by ring
        have hsumU_le : ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw (U (laplace T) lamL) m (1 - pF lamL) j ≤
            (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by
          calc _ ≤ ∑ j ∈ Ico 2 (m + 1), (m : ℝ) * w v m j :=
                sum_le_sum fun j hj => by
                  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_Ico.mp hj).2
                  have hw := (w_pos hv hv1 hvanti hjm).le
                  rw [vw_eq, sub_sub_cancel]
                  have hjr : (j : ℝ) ≤ m := by exact_mod_cast hjm
                  have hvw_le : pF lamL * w v m j ≤ w v m j := mul_le_of_le_one_left hw hp1.le
                  calc (j : ℝ) * (pF lamL * w v m j)
                      ≤ (j : ℝ) * w v m j := mul_le_mul_of_nonneg_left hvw_le (Nat.cast_nonneg j)
                    _ ≤ (m : ℝ) * w v m j := mul_le_mul_of_nonneg_right hjr hw
            _ = (m : ℝ) * ∑ j ∈ Ico 2 (m + 1), w v m j := (mul_sum ..).symm
            _ ≤ (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * εF lamL ^ 2) :=
                mul_le_mul_of_nonneg_left htl_v (Nat.cast_nonneg m)
            _ ≤ (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by
                have hεsq : 0 ≤ εF lamL ^ 2 := sq_nonneg _
                have hmc : (m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) ≤ (m : ℝ) ^ 3 := by
                  have hsub : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
                  calc (m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))
                      ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ)) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg m)) (Nat.cast_nonneg m)
                    _ = (m : ℝ) ^ 3 := by ring
                calc (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * εF lamL ^ 2)
                    = (3 / 2 : ℝ) * εF lamL ^ 2 * ((m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) := by ring
                  _ ≤ (3 / 2 : ℝ) * εF lamL ^ 2 * (m : ℝ) ^ 3 :=
                      mul_le_mul_of_nonneg_left hmc (by positivity)
                  _ = (3 / 2 : ℝ) * (m : ℝ) ^ 3 * εF lamL ^ 2 := by ring
        have hsumD_nn : 0 ≤ ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1)) :=
          sum_nonneg fun j hj => by
            have := (w_pos hu hu1 hanti (show j ≤ m by have := (mem_Ico.mp hj).2; omega)).le
            have := hs.1.1; positivity
        have hsumU_nn : 0 ≤ ∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw (U (laplace T) lamL) m (1 - pF lamL) j :=
          sum_nonneg fun j hj => by
            rw [vw_eq, sub_sub_cancel]
            have := (w_pos hv hv1 hvanti (show j ≤ m by have := (mem_Ico.mp hj).2; omega)).le
            have := hs.2.2.1; positivity
        have hdiff_split : ∑ j ∈ Ico 2 (m + 1),
            (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1) -
              vw (U (laplace T) lamL) m (1 - pF lamL) j) =
            (∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1))) -
            (∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw (U (laplace T) lamL) m (1 - pF lamL) j) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
        rw [norm_mul, Real.norm_of_nonneg (M.nonneg m), norm_div, Real.norm_of_nonneg (sq_nonneg _), hdiff_split]
        have habs : |(∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1))) -
            (∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw (U (laplace T) lamL) m (1 - pF lamL) j)| ≤
            3 * (m : ℝ) ^ 3 * εF lamL ^ 2 := by
          rw [abs_le]; constructor <;> linarith
        have hεb := hε_le lamL hlam
        have hεnn : 0 ≤ εF lamL := by dsimp [εF]; linarith [laplace_lt_one T hlam]
        have hdiv : ‖(∑ j ∈ Ico 2 (m + 1), (j : ℝ) * (w (U (laplace T) lamL) m j * (πF lamL) ^ (j + 1))) -
            (∑ j ∈ Ico 2 (m + 1), (j : ℝ) * vw (U (laplace T) lamL) m (1 - pF lamL) j)‖ / lamL ^ 2 ≤
            3 * (m : ℝ) ^ 3 * mean T ^ 2 := by
          rw [Real.norm_eq_abs, div_le_iff₀ (sq_pos_of_pos hlam)]
          calc _ ≤ 3 * (m : ℝ) ^ 3 * εF lamL ^ 2 := habs
            _ ≤ 3 * (m : ℝ) ^ 3 * (lamL * mean T) ^ 2 := by gcongr
            _ = 3 * (m : ℝ) ^ 3 * mean T ^ 2 * lamL ^ 2 := by ring
        calc M.pmf m * (‖_‖ / lamL ^ 2)
            ≤ M.pmf m * (3 * (m : ℝ) ^ 3 * mean T ^ 2) := mul_le_mul_of_nonneg_left hdiv (M.nonneg m)
          _ = (m : ℝ) ^ 3 * M.pmf m * (3 * mean T ^ 2) := by ring
    simp only [tsum_zero] at hdom
    exact hdom.congr' (by filter_upwards [self_mem_nhdsWithin] with lamL hlam; exact (hsum_div lamL hlam).symm)
  -- Assemble `(1 - mixedRU (1 - pF)) / lamL^2 → 2 * B * (mean T)^2 * B⁻¹^2 * (1 - B⁻¹) * (E[M] - Var(M))`
  have hdiff_lim : Tendsto (fun lamL =>
      (1 - mixedRU M (laplace T) (mean T) lamL lamG (1 - pF lamL)) / lamL ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) * (meanM M - varM M))) := by
    have hcomb := (hD1U1_lim.add htail_lim).const_mul B
    have hval : B * (2 * mean T ^ 2 * B⁻¹ ^ 2 * (1 - B⁻¹) * (meanM M - varM M) + 0) =
        2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) * (meanM M - varM M) := by field_simp [hBpos.ne']; ring
    rw [hval] at hcomb
    exact hcomb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with lamL hlam
      have hlp : 0 < lamL := hlam
      have hs := hπF_spec lamL hlp
      exact (small_lamL_split_eq M T hlp hg hs.1 hs.2.1 rfl hs.2.2.1 hs.2.2.2).symm)
  constructor
  · intro hover
    have hneg : 2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) * (meanM M - varM M) < 0 := by
      have hfac : 0 < 2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos T.mean_pos)) hBinv0) (by linarith)
      nlinarith
    filter_upwards [(tendsto_order.mp hdiff_lim).2 0 hneg, self_mem_nhdsWithin] with lamL hlt hlam
    have hlp : 0 < lamL := hlam
    have hpos : 0 < lamL ^ 2 := sq_pos_of_pos hlp
    have h1lt : 1 < mixedRU M (laplace T) (mean T) lamL lamG (1 - pF lamL) := by
      have := (div_neg_iff.mp hlt).resolve_left (fun h => by linarith [h.2]); linarith [this.1]
    obtain ⟨hC, κHat, πHat, hChyp, hKhyp, hp0, hpπ, hzmem, _, hlt_b⟩ := hex lamL hlp
    have hπeq' : πHat = πF lamL := by
      have hs := hπF_spec lamL hlp
      rcases lt_trichotomy πHat (πF lamL) with h | h | h
      · have := mixedRDI_strictMono_fin M T hlp hg hKhyp.2.1.1.le h hs.1.2.le; rw [hKhyp.2.2.2.2.1, hs.2.1] at this; linarith
      · exact h
      · have := mixedRDI_strictMono_fin M T hlp hg hs.1.1.le h hKhyp.2.1.2.le; rw [hKhyp.2.2.2.2.1, hs.2.1] at this; linarith
    refine ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem, hlt_b ?_⟩
    rwa [hπeq']
  · intro hunder
    have hpos_lim : 0 < 2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) * (meanM M - varM M) := by
      have hfac : 0 < 2 * mean T ^ 2 * B⁻¹ * (1 - B⁻¹) :=
        mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos T.mean_pos)) hBinv0) (by linarith)
      nlinarith
    filter_upwards [(tendsto_order.mp hdiff_lim).1 0 hpos_lim, self_mem_nhdsWithin] with lamL hgt hlam
    have hlp : 0 < lamL := hlam
    have hpos : 0 < lamL ^ 2 := sq_pos_of_pos hlp
    have hlt1 : mixedRU M (laplace T) (mean T) lamL lamG (1 - pF lamL) < 1 := by
      have := (div_pos_iff.mp hgt).resolve_right (fun h => by linarith [h.2]); linarith [this.1]
    obtain ⟨hC, κHat, πHat, hChyp, hKhyp, hp0, hpπ, hzmem, hgt_b, _⟩ := hex lamL hlp
    have hπeq' : πHat = πF lamL := by
      have hs := hπF_spec lamL hlp
      rcases lt_trichotomy πHat (πF lamL) with h | h | h
      · have := mixedRDI_strictMono_fin M T hlp hg hKhyp.2.1.1.le h hs.1.2.le; rw [hKhyp.2.2.2.2.1, hs.2.1] at this; linarith
      · exact h
      · have := mixedRDI_strictMono_fin M T hlp hg hs.1.1.le h hKhyp.2.1.2.le; rw [hKhyp.2.2.2.2.1, hs.2.1] at this; linarith
    refine ⟨hC, κHat, πHat, hChyp, hKhyp, hzmem, hgt_b ?_⟩
    rwa [hπeq']

/-- Finite third moment and `varM (negbinLaw r b) = r * b * (1 + b) > r * b = meanM (negbinLaw r b)`. -/
lemma negbin_summable_cube {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    Summable (fun m : ℕ => (m : ℝ) ^ 3 * (negbinLaw r b hr hb).pmf m) := by
  have h1 : 0 < 1 + b := by linarith
  have hy : |b / (1 + b)| < 1 := by rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
  refine (summable_nat_add_iff 3).mp ?_
  have hfact : ∀ s : ℝ, 0 < s →
      Summable (fun m : ℕ => pochR s m * (b / (1 + b)) ^ m) := fun s _ =>
    (hasSum_pochR (r := s) hy).summable
  have h3_eq : (fun m : ℕ => ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      (negbinLaw r b hr hb).pmf (m + 3)) =
      fun m : ℕ => (1 + b) ^ (-r) * (r * (r + 1) * (r + 2) * (b / (1 + b)) ^ 3) *
        (pochR (r + 3) m * (b / (1 + b)) ^ m) := by
    ext m
    have hp := pochR_add r 3 m
    have hc : ((m + 3).choose 3 : ℝ) * 6 = ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hdesc : (m + 3).choose 3 * Nat.factorial 3 = (m + 3).descFactorial 3 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hd : (m + 3).descFactorial 3 = (m + 3) * (m + 2) * (m + 1) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      rw [hd] at hdesc
      have h6 : Nat.factorial 3 = 6 := by decide
      rw [h6] at hdesc
      exact_mod_cast hdesc
    have hp3 : pochR r 3 * 6 = r * (r + 1) * (r + 2) := by
      simp [pochR, prod_range_succ, Nat.factorial]
    dsimp [negbinLaw]; rw [pow_add (b / (1 + b)) m 3]
    have hkey : pochR r (m + 3) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        r * (r + 1) * (r + 2) * pochR (r + 3) m := by
      have hp' : pochR r (m + 3) * ((m + 3).choose 3 : ℝ) = pochR r 3 * pochR (r + 3) m := by
        simpa using hp
      linear_combination 6 * hp' - pochR r (m + 3) * hc + pochR (r + 3) m * hp3
    linear_combination ((1 + b) ^ (-r) * (b / (1 + b)) ^ m * (b / (1 + b)) ^ 3) * hkey
  have hs_fall : Summable (fun m : ℕ => ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      (negbinLaw r b hr hb).pmf (m + 3)) := by
    rw [h3_eq]; exact (hfact (r + 3) (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by have := (negbinLaw r b hr hb).nonneg (m + 3); positivity)
    (fun m => ?_) (hs_fall.mul_left 9)
  have hm : ((m + 3 : ℕ) : ℝ) ^ 3 ≤ 9 * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (m : ℝ) + 3 ≤ 3 * ((m : ℝ) + 2) := by linarith
    have h2 : (m : ℝ) + 3 ≤ 3 * ((m : ℝ) + 1) := by linarith
    push_cast
    calc ((m : ℝ) + 3) ^ 3 = ((m : ℝ) + 3) * ((m : ℝ) + 3) * ((m : ℝ) + 3) := by ring
      _ ≤ ((m : ℝ) + 3) * (3 * ((m : ℝ) + 2)) * (3 * ((m : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 (by linarith) (by positivity)
      _ = 9 * (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1)) := by ring
  have hpmf := (negbinLaw r b hr hb).nonneg (m + 3)
  nlinarith

lemma negbin_overdispersed {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    meanM (negbinLaw r b hr hb) < varM (negbinLaw r b hr hb) := by
  set M := negbinLaw r b hr hb
  have h3 := negbin_summable_cube hr hb
  have h2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * M.pmf m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (sq_nonneg _) (M.nonneg m)) (fun m => by
      cases m with
      | zero => simp
      | succ m =>
        have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        exact mul_le_mul_of_nonneg_right (by nlinarith) (M.nonneg _)) h3
  have hsub := meanM_sub_varM M h2
  have hm := negbin_meanM hr hb
  have h1 : 0 < 1 + b := by linarith
  have hy : |b / (1 + b)| < 1 := by rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
  have hfact2 : factM2 M = r * (r + 1) * b ^ 2 := by
    have hs : Summable (fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * M.pmf m) :=
      (h2.sub M.summable_mean).congr fun m => by ring
    unfold factM2
    rw [← hs.sum_add_tsum_nat_add 2]
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, sub_self, mul_zero, zero_add]
    have heq : (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * M.pmf (m + 2)) =
        fun m : ℕ => (1 + b) ^ (-r) * (r * (r + 1) * (b / (1 + b)) ^ 2) *
          (pochR (r + 2) m * (b / (1 + b)) ^ m) := by
      ext m
      have hp := pochR_add r 2 m
      have hc : ((m + 2).choose 2 : ℝ) * 2 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have hdesc : (m + 2).choose 2 * Nat.factorial 2 = (m + 2).descFactorial 2 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        have hd : (m + 2).descFactorial 2 = (m + 2) * (m + 1) := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
        rw [hd] at hdesc
        have h2 : Nat.factorial 2 = 2 := by decide
        rw [h2] at hdesc
        exact_mod_cast hdesc
      have hp2 : pochR r 2 * 2 = r * (r + 1) := by
        simp [pochR, prod_range_succ, Nat.factorial]
      dsimp [M, negbinLaw]; rw [pow_add (b / (1 + b)) m 2]
      have hkey : pochR r (m + 2) * ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) =
          r * (r + 1) * pochR (r + 2) m := by
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hp' : pochR r (m + 2) * ((m + 2).choose 2 : ℝ) = pochR r 2 * pochR (r + 2) m := by
          simpa using hp
        rw [hm1]
        linear_combination 2 * hp' - pochR r (m + 2) * hc + pochR (r + 2) m * hp2
      linear_combination ((1 + b) ^ (-r) * (b / (1 + b)) ^ m * (b / (1 + b)) ^ 2) * hkey
    rw [heq, tsum_mul_left, (hasSum_pochR (r := r + 2) hy).tsum_eq]
    have e : 1 - b / (1 + b) = (1 + b)⁻¹ := by field_simp; ring
    rw [e, Real.inv_rpow h1.le, ← Real.rpow_neg h1.le, neg_neg]
    have hpow : (1 + b) ^ (-r) * (1 + b) ^ (r + 2) = (1 + b) ^ 2 := by
      rw [← Real.rpow_add h1]; norm_cast; norm_num
    calc (1 + b) ^ (-r) * (r * (r + 1) * (b / (1 + b)) ^ 2) * (1 + b) ^ (r + 2)
        = r * (r + 1) * b ^ 2 / (1 + b) ^ 2 * ((1 + b) ^ (-r) * (1 + b) ^ (r + 2)) := by
          rw [div_pow]; ring
      _ = r * (r + 1) * b ^ 2 / (1 + b) ^ 2 * (1 + b) ^ 2 := by rw [hpow]
      _ = r * (r + 1) * b ^ 2 := by field_simp
  rw [hm, hfact2] at hsub
  linarith [show 0 < r * b ^ 2 by positivity]

/-- **Theorem (Complete Negative Binomial phase transition for all `r > 1`)**:
for EVERY `r > 1`, `b > 0`, `T : InfectiousPeriod` (no moment assumption beyond finite mean,
no assumption `P(T_I = 0) = 0`), and `λ_G > 0` with `λ_G * E[T_I] > 1`:
- `h̃_D(λ_L) < h_C(λ_L)` for all sufficiently small `λ_L > 0`, AND
- `h_C(λ_L) < h̃_D(λ_L)` for all sufficiently large `λ_L`.

Together with `negbin_le_one_hd_lt_hc` (`0 < r ≤ 1`: `h̃_D < h_C` for ALL `λ_L > 0`) and
`negbin_one_limit_eq` (`r = 1`: gap `→ 0` as `λ_L → ∞`), this closes the entire `(r, b, λ_L)`
asymptotic phase diagram of the Negative Binomial housemate family. -/
theorem negbin_gt_one_phase_transition {r b : ℝ} (hr : 1 < r) (hb : 0 < b)
    (T : InfectiousPeriod) {lamG : ℝ} (hg : 0 < lamG) (hB : 1 < lamG * mean T) :
    let M := negbinLaw r b (by linarith) hb
    (∀ᶠ lamL in nhdsWithin 0 (Set.Ioi 0), MixedHerdLt M (laplace T) (mean T) lamL lamG) ∧
    (∀ᶠ lamL in atTop, MixedHerdGt M (laplace T) (mean T) lamL lamG) := by
  intro M
  have hr0 : 0 < r := by linarith
  refine ⟨(small_lamL_dispersion_dichotomy M (negbin_summable_cube hr0 hb) T hg hB).1
      (negbin_overdispersed hr0 hb),
    large_lamL_negbin_gt hr hb T hg (by
      have hq1 := zeroMass_lt_one T
      have : 0 < (1 - zeroMass T) * r * b := by positivity
      nlinarith)⟩

end Bio.HouseholdMixed
