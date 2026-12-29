import Mathlib

/-!
# Mixed-Household-Size Herd Immunity: Unconditional Formalization (Milestone 1)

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
  families are proved **unconditionally** from the model recurrences `beta`, `mu`,
  `finalSizeProb`, and `InfectiousPeriod`, with no assumed weight identities.

Main theorems (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
- `mixed_herd_immunity_exists_unique`: existence, uniqueness, and equal-mass threshold
  comparison bridge for any `HousemateLaw` with finite mean and positive mass on `m ≥ 1`.
- `binomial_hd_gt_hc`: `hC < h̃_D` for `M ~ Binomial(m, a)`, `m ≥ 1`, `0 < a ≤ 1`.
- `common_size_hd_gt_hc`: Conjecture 4.12 for all `n ≥ 2` (corollary at `a = 1`).
- `poisson_hd_gt_hc`: `hC < h̃_D` for `M ~ Poisson(b)`, `b > 0`.
- `negbin_le_one_hd_lt_hc`: `h̃_D < hC` for `M ~ NegBin(r, b)`, `b > 0`, `0 < r ≤ 1`.
- `logarithmic_hd_lt_hc`: strict reversal for logarithmic household sizes (`r = 1`).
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

/-- Mean size `μ_m` of a local epidemic started by one infection in a household
with `m` susceptible members. -/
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

end Bio.HouseholdMixed

