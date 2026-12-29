import Mathlib

/-!
Complete Lean 4.33.1 formalization of the real-exponent multistationarity
dichotomy for Feliu-Helmer network (30):
  `(b i - a i) * (l₁ * ∏ j, x j ^ (a j) - l₂ * ∏ j, x j ^ (b j)) - c i * x i + κ i = 0`.

This standalone file proves (with zero `sorry` and only standard axioms):
1. `exists_finset_roots_of_alternating`: IVT root-counting lemma.
2. `theorem_C_unbounded_multistationarity`: for every `n ≥ 2` and every positive
   real tuple `d : Fin n → ℝ` with `∑_{i < n-1} d i < 1` and `d (n-1) = 1`, there
   exist monotone real exponents `a, b : Fin n → ℝ` (`0 < a i`, `b i = a i + d i`)
   and positive rates yielding a `Finset` of `2 * n + 1` distinct positive steady states.
3. `theorem_B_sharpness_five_steady_states`: corollary at `n = 2` — for every real
   `d₀ ∈ (0, 1)`, monotone real exponents with `b 0 - a 0 = d₀` and `b 1 - a 1 = 1`
   attain at least `5` distinct positive steady states.
4. `sharpness_n1_encard_eq_three`: exact integer witness `n = 1, a = (2), b = (3),
   l₁ = 7, l₂ = 1, c = (14), κ = (8)` with exact positive steady states `{1, 2, 4}`
   and `encard = 3`.
-/

noncomputable section

namespace FeliuHelmerDichotomy

open Set Filter Topology

/-- Real-exponent network (30) data (matches `FeliuHelmerReal.RealModel`). -/
structure RealModel (n : ℕ) where
  a : Fin n → ℝ
  b : Fin n → ℝ
  c : Fin n → ℝ
  κ : Fin n → ℝ
  l₁ : ℝ
  l₂ : ℝ
  a_nonneg : ∀ i, 0 ≤ a i
  b_nonneg : ∀ i, 0 ≤ b i
  c_pos : ∀ i, 0 < c i
  κ_pos : ∀ i, 0 < κ i
  l₁_pos : 0 < l₁
  l₂_pos : 0 < l₂

namespace RealModel

def d {n : ℕ} (M : RealModel n) (i : Fin n) : ℝ := M.b i - M.a i
def flux {n : ℕ} (M : RealModel n) (x : Fin n → ℝ) : ℝ :=
  M.l₁ * (∏ j, (x j) ^ (M.a j)) - M.l₂ * (∏ j, (x j) ^ (M.b j))
def steady {n : ℕ} (M : RealModel n) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, M.d i * M.flux x - M.c i * x i + M.κ i = 0

end RealModel

/-- Exact sharpness for `n = 1`: `a = (2), b = (3), l₁ = 7, l₂ = 1, c = (14), κ = (8)`
has exact positive steady-state set `{1, 2, 4}` and `encard = 3`. -/
theorem sharpness_n1_encard_eq_three :
    let M : RealModel 1 :=
      { a := fun _ => 2
        b := fun _ => 3
        c := fun _ => 14
        κ := fun _ => 8
        l₁ := 7
        l₂ := 1
        a_nonneg := fun _ => by norm_num
        b_nonneg := fun _ => by norm_num
        c_pos := fun _ => by norm_num
        κ_pos := fun _ => by norm_num
        l₁_pos := by norm_num
        l₂_pos := by norm_num }
    {x | M.steady x} = {fun _ => (1 : ℝ), fun _ => (2 : ℝ), fun _ => (4 : ℝ)} ∧
    {x | M.steady x}.encard = 3 := by
  intro M
  have hset : {x | M.steady x} = {fun _ => (1 : ℝ), fun _ => (2 : ℝ), fun _ => (4 : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, RealModel.steady, RealModel.d, RealModel.flux, M,
      Fin.forall_fin_one, Fin.prod_univ_one, mem_insert_iff, mem_singleton_iff]
    have hp2 : x 0 ^ (2 : ℝ) = (x 0) ^ (2 : ℕ) := by exact_mod_cast Real.rpow_natCast (x 0) 2
    have hp3 : x 0 ^ (3 : ℝ) = (x 0) ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast (x 0) 3
    rw [hp2, hp3]
    constructor
    · rintro ⟨_, heq⟩
      have hfac : (x 0 - 1) * (x 0 - 2) * (x 0 - 4) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h12 | h4
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; funext i; fin_cases i; exact (by linarith : x 0 = 1)
        · right; left; funext i; fin_cases i; exact (by linarith : x 0 = 2)
      · right; right; funext i; fin_cases i; exact (by linarith : x 0 = 4)
    · rintro (rfl | rfl | rfl) <;> constructor <;> norm_num
  refine ⟨hset, ?_⟩
  rw [hset]
  let x1 : Fin 1 → ℝ := fun _ => 1
  let x2 : Fin 1 → ℝ := fun _ => 2
  let x4 : Fin 1 → ℝ := fun _ => 4
  have h12 : x1 ≠ x2 := fun h => by have := congrFun h 0; norm_num [x1, x2] at this
  have h14 : x1 ≠ x4 := fun h => by have := congrFun h 0; norm_num [x1, x4] at this
  have h24 : x2 ≠ x4 := fun h => by have := congrFun h 0; norm_num [x2, x4] at this
  change ({x1, x2, x4} : Set (Fin 1 → ℝ)).encard = 3
  rw [Set.encard_insert_of_notMem (by simp [h12, h14]),
      Set.encard_insert_of_notMem (by simp [h24]),
      Set.encard_singleton]
  norm_num

/-- IVT root-counting lemma: `k + 1` strictly ordered points with strictly alternating
signs of a continuous function yield `k` distinct roots in `(t 0, t k)`. -/
lemma exists_finset_roots_of_alternating {k : ℕ} {f : ℝ → ℝ} {t : Fin (k + 1) → ℝ}
    (ht : StrictMono t)
    (hcont : ContinuousOn f (Icc (t 0) (t ⟨k, Nat.lt_succ_self k⟩)))
    (hsgn : ∀ m : Fin (k + 1), 0 < (-1 : ℝ) ^ m.val * f (t m)) :
    ∃ S : Finset ℝ, S.card = k ∧ ∀ u ∈ S, t 0 < u ∧ u < t ⟨k, Nat.lt_succ_self k⟩ ∧ f u = 0 := by
  have hroot : ∀ j : Fin k, ∃ u ∈ Ioo (t j.castSucc) (t j.succ), f u = 0 := by
    intro j
    have hlt : t j.castSucc < t j.succ := ht (Fin.castSucc_lt_succ)
    have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc (t 0) (t ⟨k, Nat.lt_succ_self k⟩) :=
      Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
    have hc : ContinuousOn f (Icc (t j.castSucc) (t j.succ)) := hcont.mono hsub
    have h1 := hsgn j.castSucc
    have h2 := hsgn j.succ
    have hev : Even j.val ∨ Odd j.val := Nat.even_or_odd j.val
    rcases hev with he | ho
    · have hp1 : (-1 : ℝ) ^ j.val = 1 := he.neg_one_pow
      have hp2 : (-1 : ℝ) ^ (j.val + 1) = -1 := (he.add_one).neg_one_pow
      have hf1 : 0 < f (t j.castSucc) := by simpa [Fin.val_castSucc, hp1] using h1
      have hf2 : f (t j.succ) < 0 := by
        simp only [Fin.val_succ, hp2] at h2; linarith
      have h0mem : (0 : ℝ) ∈ Ioo (f (t j.succ)) (f (t j.castSucc)) := ⟨hf2, hf1⟩
      rcases intermediate_value_Ioo' hlt.le hc h0mem with ⟨u, hu, hfu⟩
      exact ⟨u, hu, hfu⟩
    · have hp1 : (-1 : ℝ) ^ j.val = -1 := ho.neg_one_pow
      have hp2 : (-1 : ℝ) ^ (j.val + 1) = 1 := (ho.add_one).neg_one_pow
      have hf1 : f (t j.castSucc) < 0 := by
        simp only [Fin.val_castSucc, hp1] at h1; linarith
      have hf2 : 0 < f (t j.succ) := by simpa [Fin.val_succ, hp2] using h2
      have h0mem : (0 : ℝ) ∈ Ioo (f (t j.castSucc)) (f (t j.succ)) := ⟨hf1, hf2⟩
      rcases intermediate_value_Ioo hlt.le hc h0mem with ⟨u, hu, hfu⟩
      exact ⟨u, hu, hfu⟩
  choose r hr_mem hr_zero using hroot
  have hr_strict : StrictMono r := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    calc
      r i < t i.succ := (hr_mem i).2
      _ ≤ t j.castSucc := ht.monotone hle
      _ < r j := (hr_mem j).1
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    refine ⟨lt_of_le_of_lt (ht.monotone (Fin.zero_le _)) (hr_mem j).1,
            lt_of_lt_of_le (hr_mem j).2 (ht.monotone (Fin.le_last _)),
            hr_zero j⟩

/-- Key 2-line bound: `Real.log (1 + x) ≤ (2 / α) * (1 + x) ^ (α / 2)` for `α > 0, x ≥ 0`. -/
lemma log_one_add_le_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ (2 / α) * (1 + x) ^ (α / 2) := by
  have h1x : 0 < 1 + x := by linarith
  have hp : 0 < (1 + x) ^ (α / 2) := Real.rpow_pos_of_pos h1x _
  have hlog : Real.log ((1 + x) ^ (α / 2)) ≤ (1 + x) ^ (α / 2) - 1 :=
    Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow h1x] at hlog
  have hpos2 : 0 < α / 2 := by linarith
  have hstep : (α / 2) * Real.log (1 + x) ≤ (1 + x) ^ (α / 2) := by linarith
  have hmul : (2 / α) * ((α / 2) * Real.log (1 + x)) ≤ (2 / α) * (1 + x) ^ (α / 2) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  have hcancel : (2 / α) * ((α / 2) * Real.log (1 + x)) = Real.log (1 + x) := by
    field_simp [hα.ne']
  linarith

/-- For `α > 0` and `t > 0`, `ρ ^ α * log (1 + t / ρ) → 0` as `ρ → 0⁺`. -/
lemma tendsto_rpow_mul_log_one_add_div {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Tendsto (fun ρ : ℝ => ρ ^ α * Real.log (1 + t / ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      0 ≤ ρ ^ α * Real.log (1 + t / ρ) ∧
      ρ ^ α * Real.log (1 + t / ρ) ≤ (2 / α) * (ρ ^ (α / 2) * (ρ + t) ^ (α / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρp : 0 < ρ := hρ
    refine ⟨mul_nonneg (Real.rpow_pos_of_pos hρp _).le (Real.log_nonneg (by linarith [div_pos ht hρp])), ?_⟩
    have hl := log_one_add_le_rpow hα (div_pos ht hρp).le
    have h1 : 1 + t / ρ = (ρ + t) / ρ := by field_simp [hρp.ne']
    have h2 : ρ ^ α * ((ρ + t) / ρ) ^ (α / 2) = ρ ^ (α / 2) * (ρ + t) ^ (α / 2) := by
      rw [Real.div_rpow (by linarith) hρp.le]
      have hsplit : ρ ^ α = ρ ^ (α / 2) * ρ ^ (α / 2) := by
        rw [← Real.rpow_add hρp]; congr 1; ring
      rw [hsplit]
      field_simp [(Real.rpow_pos_of_pos hρp (α / 2)).ne']
    calc
      ρ ^ α * Real.log (1 + t / ρ)
        ≤ ρ ^ α * ((2 / α) * (1 + t / ρ) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hρp _).le
      _ = (2 / α) * (ρ ^ α * ((ρ + t) / ρ) ^ (α / 2)) := by rw [h1]; ring
      _ = (2 / α) * (ρ ^ (α / 2) * (ρ + t) ^ (α / 2)) := by rw [h2]
  have hrhs : Tendsto (fun ρ : ℝ => (2 / α) * (ρ ^ (α / 2) * (ρ + t) ^ (α / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => ρ ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : α / 2 ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ρ : ℝ => (ρ + t) ^ (α / 2)) (𝓝[>] 0) (𝓝 (t ^ (α / 2))) := by
      have hc : ContinuousAt (fun ρ : ℝ => (ρ + t) ^ (α / 2)) 0 :=
        ((continuous_id.add continuous_const).continuousAt).rpow_const (Or.inl (by dsimp; linarith))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((h1.mul h2).const_mul (2 / α))
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hrhs

/-- `ρ ^ α * log ρ → 0` as `ρ → 0⁺` for `α > 0`. -/
lemma tendsto_rpow_mul_log {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ρ : ℝ => ρ ^ α * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_log_one_add_div hα zero_lt_one
  have hbound : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      -(ρ ^ α * Real.log (1 + 1 / ρ)) ≤ ρ ^ α * Real.log ρ ∧ ρ ^ α * Real.log ρ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have hρp : 0 < ρ := hρ.1
    have hρ1 : ρ < 1 := hρ.2
    have hpos : 0 < ρ ^ α := Real.rpow_pos_of_pos hρp _
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hρp.le hρ1.le)⟩
    have hle : -Real.log ρ ≤ Real.log (1 + 1 / ρ) := by
      rw [← Real.log_inv, show ρ⁻¹ = 1 / ρ by ring]
      exact Real.log_le_log (div_pos zero_lt_one hρp) (by linarith)
    nlinarith
  have hneg : Tendsto (fun ρ : ℝ => -(ρ ^ α * Real.log (1 + 1 / ρ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- `(1 - exp (-u)) / u → 1` as `u → 0` (`u ≠ 0`). -/
lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ => (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id 0).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-0) * (-1)) 0 :=
      (Real.hasDerivAt_exp _).comp 0 h1
    exact ((hasDerivAt_const 0 (1 : ℝ)).fun_sub h2).congr_deriv (by simp)
  have hslope := hd.tendsto_slope_zero
  exact (by simpa [slope_def_field, div_eq_inv_mul] using hslope)

/-- `η ^ η → 1` as `η → 0⁺`. -/
lemma tendsto_rpow_self_nhdsGT_zero :
    Tendsto (fun η : ℝ => η ^ η) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun η : ℝ => η * Real.log η) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_rpow_mul_log zero_lt_one
  have hexp : Tendsto (fun η : ℝ => Real.exp (η * Real.log η)) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog
  have hexp' : Tendsto (fun η : ℝ => Real.exp (η * Real.log η)) (𝓝[>] 0) (𝓝 1) := by simpa using hexp
  refine hexp'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [Real.rpow_def_of_pos hη, mul_comm]

/-- Partial sum `S_k = ∑_{i ≤ k} d i`. -/
def partialD {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val ≤ k then d i else 0

/-- Tail function `H^(k)(t)` used in the downward induction of Theorem C. -/
def Htail {n : ℕ} (d r a : Fin n → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (1 - ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (1 + t / r i) ^ (-a i)) /
    (t ^ (partialD d (k - 1)) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (t + r i) ^ (d i))

lemma partialD_lt_one {n : ℕ} {d : Fin n → ℝ}
    (hd_pos : ∀ i, 0 < d i)
    (hS : (∑ i : Fin n, if i.val + 1 < n then d i else 0) < 1)
    {k : ℕ} (hk : k + 1 < n) :
    partialD d k < 1 := by
  have hle : partialD d k ≤ ∑ i : Fin n, if i.val + 1 < n then d i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i.val ≤ k
    · have h2 : i.val + 1 < n := by omega
      simp [h1, h2]
    · by_cases h2 : i.val + 1 < n
      · simp [h1, h2, (hd_pos i).le]
      · simp [h1, h2]
  linarith

lemma partialD_pos {n : ℕ} {d : Fin n → ℝ} (hn : 1 ≤ n) (hd_pos : ∀ i, 0 < d i) (k : ℕ) :
    0 < partialD d k := by
  refine Finset.sum_pos' (fun i _ => by split_ifs <;> linarith [hd_pos i]) ?_
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  simp [hd_pos]

lemma partialD_succ_eq {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    partialD d k = partialD d (k - 1) + (if k = 0 then 0 else d ⟨k, hk⟩) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [partialD]
  · simp only [hk0, ↓reduceIte, partialD]
    have : ∀ i : Fin n,
        (if i.val ≤ k then d i else 0) =
        (if i.val ≤ k - 1 then d i else 0) + (if i = ⟨k, hk⟩ then d i else 0) := by
      intro i
      by_cases h1 : i.val = k
      · have hi : i = ⟨k, hk⟩ := Fin.ext h1
        have hlt : ¬(i.val ≤ k - 1) := by omega
        have hle : i.val ≤ k := by omega
        simp [hi, show ¬(k ≤ k - 1) by omega]
      · have hi : i ≠ ⟨k, hk⟩ := fun h => h1 (congrArg Fin.val h)
        have hiff : i.val ≤ k ↔ i.val ≤ k - 1 := by omega
        simp [hi, hiff]
    rw [show (∑ i : Fin n, if i.val ≤ k then d i else 0) =
          ∑ i : Fin n, ((if i.val ≤ k - 1 then d i else 0) + (if i = ⟨k, hk⟩ then d i else 0))
          from Finset.sum_congr rfl fun i _ => this i,
        Finset.sum_add_distrib]
    simp

/-- `log 2 / 2 > 1 / 8`. -/
lemma log_two_div_two_gt_one_eighth : (1 / 8 : ℝ) < Real.log 2 / 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- Main downward induction step for Theorem C: for each `q ≤ n - 2` (`k = n - 1 - q`),
there exist positive tail parameters and `2*q + 3` strictly ordered positive points
alternating the sign of `Htail - 1/8`. -/
lemma theorem_C_induction {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℝ)
    (hd_pos : ∀ i, 0 < d i)
    (hS : (∑ i : Fin n, if i.val + 1 < n then d i else 0) < 1)
    (hd_last : d ⟨n - 1, by omega⟩ = 1) :
    ∀ q : ℕ, q ≤ n - 2 →
      let k := n - 1 - q
      ∃ (r a : Fin n → ℝ) (t : Fin (2 * q + 3) → ℝ),
        (∀ i : Fin n, k ≤ i.val → 0 < r i ∧ 0 < a i) ∧
        0 < t 0 ∧ StrictMono t ∧
        ∀ m : Fin (2 * q + 3), 0 < (-1 : ℝ) ^ (m.val + 1) * (Htail d r a k (t m) - 1 / 8) := by
  intro q
  induction q with
  | zero =>
    intro _
    dsimp only
    let kn : ℕ := n - 1
    let idxLast : Fin n := ⟨n - 1, by omega⟩
    let r : Fin n → ℝ := fun _ => 1
    let a : Fin n → ℝ := fun _ => 1
    have hfilt : Finset.univ.filter (fun i : Fin n => kn ≤ i.val) = {idxLast} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, idxLast, kn]
      omega
    have hH_eq : ∀ u : ℝ, 0 < u →
        Htail d r a kn u = u ^ (1 - partialD d (kn - 1)) / (1 + u) ^ 2 := by
      intro u hu
      dsimp [Htail]
      rw [hfilt, Finset.prod_singleton, Finset.prod_singleton]
      have hdL : d idxLast = 1 := hd_last
      simp only [r, a, hdL, div_one, Real.rpow_one, Real.rpow_neg_one]
      have h1u : 0 < 1 + u := by linarith
      have hrel : u ^ (1 - partialD d (kn - 1)) = u / u ^ partialD d (kn - 1) := by
        rw [Real.rpow_sub hu, Real.rpow_one]
      rw [hrel]
      field_simp [h1u.ne', (Real.rpow_pos_of_pos hu _).ne']
      ring
    have hexp_pos : 0 < 1 - partialD d (kn - 1) := by
      have := partialD_lt_one hd_pos hS (k := kn - 1) (by omega)
      linarith
    have hlim0 : Tendsto (fun u : ℝ => u ^ (1 - partialD d (kn - 1)) / (1 + u) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ (1 - partialD d (kn - 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hexp_pos.ne'] using
          (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ => (1 + u) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : Tendsto (fun u : ℝ => (1 + u) ^ 2) (𝓝 0) (𝓝 ((1 + 0) ^ 2)) :=
          ((continuous_const.add continuous_id).pow 2).continuousAt.tendsto
        have hc1 : Tendsto (fun u : ℝ => (1 + u) ^ 2) (𝓝 0) (𝓝 1) := by simpa using hc
        exact hc1.mono_left nhdsWithin_le_nhds
      exact (by simpa [Pi.div_def] using h1.div h2 one_ne_zero)
    have hev : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 ∧ u ^ (1 - partialD d (kn - 1)) / (1 + u) ^ 2 < 1 / 8 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with u h1 h2
      exact ⟨h1.2, h2⟩
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨c, ⟨hc1, hcH⟩, hc0⟩
    let t : Fin 3 → ℝ := ![c, 1, 16]
    have ht_mono : StrictMono t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (simp_all [t]; try linarith)
    refine ⟨r, a, t, fun _ _ => ⟨zero_lt_one, zero_lt_one⟩, hc0, ht_mono, fun m => ?_⟩
    fin_cases m
    · change 0 < (-1 : ℝ) ^ (0 + 1) * (Htail d r a kn c - 1 / 8)
      rw [hH_eq c hc0]; norm_num; linarith
    · change 0 < (-1 : ℝ) ^ (1 + 1) * (Htail d r a kn 1 - 1 / 8)
      rw [hH_eq 1 zero_lt_one, Real.one_rpow]; norm_num
    · change 0 < (-1 : ℝ) ^ (2 + 1) * (Htail d r a kn 16 - 1 / 8)
      rw [hH_eq 16 (by norm_num)]
      have hS_pos : 0 < partialD d (kn - 1) := partialD_pos (by omega) hd_pos _
      have h16 : (16 : ℝ) ^ (1 - partialD d (kn - 1)) ≤ 16 := by
        calc (16 : ℝ) ^ (1 - partialD d (kn - 1)) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 16 := Real.rpow_one 16
      norm_num at h16 ⊢
      linarith
  | succ q ih =>
    intro hq
    rcases ih (by omega) with ⟨r_old, a_old, t_old, hpos_old, ht0_old, htmono_old, hsgn_old⟩
    let k : ℕ := n - 1 - q
    let k' : ℕ := n - 1 - (q + 1)
    have hk_eq : k' + 1 = k := by omega
    have hk'_ge1 : 1 ≤ k' := by omega
    have hk'_lt : k' < n := by omega
    have hk'_succ_lt : k' + 1 < n := by omega
    let ik' : Fin n := ⟨k', hk'_lt⟩
    let Sk' : ℝ := partialD d k'
    let Sk'm : ℝ := partialD d (k' - 1)
    have hSk'_lt1 : Sk' < 1 := partialD_lt_one hd_pos hS hk'_succ_lt
    have hSk'm_lt1 : Sk'm < 1 := partialD_lt_one hd_pos hS (by omega)
    have hSk'_eq : Sk' = Sk'm + d ik' := by
      have := partialD_succ_eq d k' hk'_lt
      have hne0 : k' ≠ 0 := by omega
      simpa [Sk', Sk'm, ik', hne0] using this
    have hSk'_pos : 0 < Sk' := partialD_pos (by omega) hd_pos k'
    have hdk'_lt1 : d ik' < 1 := by
      have := partialD_pos (by omega) hd_pos (k' - 1)
      linarith
    have hdk'_pos : 0 < d ik' := hd_pos ik'
    -- Define Φ(τ) = log(1 + τ) / (τ ^ Sk'm * (1 + τ) ^ d ik')
    let Φ : ℝ → ℝ := fun τ => Real.log (1 + τ) / (τ ^ Sk'm * (1 + τ) ^ d ik')
    have hΦ_one : (1 / 8 : ℝ) < Φ 1 := by
      dsimp [Φ]
      rw [Real.one_rpow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
      have h2pow : (2 : ℝ) ^ d ik' < 2 := by
        calc (2 : ℝ) ^ d ik' < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdk'_lt1
          _ = 2 := Real.rpow_one 2
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hpos : 0 < (2 : ℝ) ^ d ik' := Real.rpow_pos_of_pos (by norm_num) _
      rw [lt_div_iff₀ hpos]; linarith
    have hΦ_zero : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
      have hbound : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 ≤ Φ τ ∧ Φ τ ≤ τ ^ (1 - Sk'm) := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hτp : 0 < τ := hτ
        have h1τ : 1 ≤ 1 + τ := by linarith
        refine ⟨div_nonneg (Real.log_nonneg h1τ)
                  (mul_nonneg (Real.rpow_pos_of_pos hτp _).le (Real.rpow_pos_of_pos (by linarith) _).le), ?_⟩
        have hlog : Real.log (1 + τ) ≤ τ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + τ by linarith)]
        have hden : τ ^ Sk'm ≤ τ ^ Sk'm * (1 + τ) ^ d ik' :=
          le_mul_of_one_le_right (Real.rpow_pos_of_pos hτp _).le (Real.one_le_rpow h1τ hdk'_pos.le)
        calc
          Φ τ ≤ τ / (τ ^ Sk'm * (1 + τ) ^ d ik') :=
            div_le_div_of_nonneg_right hlog (mul_nonneg (Real.rpow_pos_of_pos hτp _).le (Real.rpow_pos_of_pos (by linarith) _).le)
          _ ≤ τ / τ ^ Sk'm := div_le_div_of_nonneg_left hτp.le (Real.rpow_pos_of_pos hτp _) hden
          _ = τ ^ (1 - Sk'm) := by rw [Real.rpow_sub hτp, Real.rpow_one]
      have hrhs : Tendsto (fun τ : ℝ => τ ^ (1 - Sk'm)) (𝓝[>] 0) (𝓝 0) := by
        exact (by simpa [Real.zero_rpow (by linarith : 1 - Sk'm ≠ 0)] using
          (Real.continuousAt_rpow_const (0 : ℝ) (1 - Sk'm) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds)
      exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hrhs
    have hev_c0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < 1 ∧ Φ τ < 1 / 8 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hΦ_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with τ h1 h2
      exact ⟨h1.2, h2⟩
    rcases (hev_c0.and self_mem_nhdsWithin).exists with ⟨c, ⟨hc1, hcΦ⟩, hc0⟩
    -- Define tail sets and parameter family in ρ
    let S_old : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
    let S_new : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k' ≤ i.val)
    have hS_split : S_new = insert ik' S_old := by
      ext i; simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ik']
      omega
    have hik'_not_mem : ik' ∉ S_old := by
      simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and, ik']; omega
    let C : ℝ := ∏ i ∈ S_old, (r_old i) ^ (d i)
    have hC_pos : 0 < C := Finset.prod_pos fun i hi =>
      Real.rpow_pos_of_pos (hpos_old i (Finset.mem_filter.mp hi).2).1 _
    let Dfn : ℝ → ℝ := fun ρ => C * ρ ^ Sk'
    let r_fam : ℝ → Fin n → ℝ := fun ρ i => if i = ik' then ρ else r_old i
    let a_fam : ℝ → Fin n → ℝ := fun ρ i => if i = ik' then Dfn ρ else a_old i
    have hH_split : ∀ ρ u : ℝ,
        Htail d (r_fam ρ) (a_fam ρ) k' u =
        (1 - (1 + u / ρ) ^ (-Dfn ρ) * ∏ i ∈ S_old, (1 + u / r_old i) ^ (-a_old i)) /
          (u ^ Sk'm * (u + ρ) ^ d ik' * ∏ i ∈ S_old, (u + r_old i) ^ (d i)) := by
      intro ρ u
      dsimp [Htail]
      change (1 - ∏ i ∈ S_new, (1 + u / r_fam ρ i) ^ (-a_fam ρ i)) /
        (u ^ Sk'm * ∏ i ∈ S_new, (u + r_fam ρ i) ^ (d i)) = _
      rw [hS_split, Finset.prod_insert hik'_not_mem, Finset.prod_insert hik'_not_mem]
      have hp1 : ∏ i ∈ S_old, (1 + u / r_fam ρ i) ^ (-a_fam ρ i) =
          ∏ i ∈ S_old, (1 + u / r_old i) ^ (-a_old i) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ ik' := fun h => hik'_not_mem (h ▸ hi)
          simp [r_fam, a_fam, hne]
      have hp2 : ∏ i ∈ S_old, (u + r_fam ρ i) ^ (d i) =
          ∏ i ∈ S_old, (u + r_old i) ^ (d i) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ ik' := fun h => hik'_not_mem (h ▸ hi)
          simp [r_fam, hne]
      rw [hp1, hp2]
      simp only [r_fam, a_fam, ↓reduceIte, mul_assoc]
    -- Limit (i): fixed u > 0 gives Htail(r_fam ρ, a_fam ρ, k', u) → Htail(r_old, a_old, k, u)
    have hlim_fixed : ∀ u : ℝ, 0 < u →
        Tendsto (fun ρ : ℝ => Htail d (r_fam ρ) (a_fam ρ) k' u) (𝓝[>] 0) (𝓝 (Htail d r_old a_old k u)) := by
      intro u hu
      have hf1 : Tendsto (fun ρ : ℝ => (1 + u / ρ) ^ (-Dfn ρ)) (𝓝[>] 0) (𝓝 1) := by
        have harg : Tendsto (fun ρ : ℝ => -Dfn ρ * Real.log (1 + u / ρ)) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun ρ : ℝ => -C * (ρ ^ Sk' * Real.log (1 + u / ρ))) (𝓝[>] 0) (𝓝 0) := by
            simpa using (tendsto_rpow_mul_log_one_add_div hSk'_pos hu).const_mul (-C)
          exact h0.congr fun ρ => by dsimp [Dfn]; ring
        have hexp : Tendsto (fun ρ : ℝ => Real.exp (-Dfn ρ * Real.log (1 + u / ρ))) (𝓝[>] 0) (𝓝 1) := by
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
        refine hexp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        rw [Real.rpow_def_of_pos (by have hρp : 0 < ρ := hρ; positivity), mul_comm]
      have hnum : Tendsto (fun ρ : ℝ => 1 - (1 + u / ρ) ^ (-Dfn ρ) * ∏ i ∈ S_old, (1 + u / r_old i) ^ (-a_old i))
          (𝓝[>] 0) (𝓝 (1 - ∏ i ∈ S_old, (1 + u / r_old i) ^ (-a_old i))) := by
        simpa using tendsto_const_nhds.sub (hf1.mul tendsto_const_nhds)
      have hden_fac : Tendsto (fun ρ : ℝ => (u + ρ) ^ d ik') (𝓝[>] 0) (𝓝 (u ^ d ik')) := by
        have hc : ContinuousAt (fun ρ : ℝ => (u + ρ) ^ d ik') 0 :=
          ((continuous_const.add continuous_id (X := ℝ)).continuousAt (x := (0 : ℝ))).rpow_const (Or.inl (by dsimp; linarith))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hden_lim : u ^ Sk'm * u ^ d ik' = u ^ (partialD d (k - 1)) := by
        rw [← Real.rpow_add hu, ← hSk'_eq, show k - 1 = k' by omega]
      have hP_pos : 0 < ∏ i ∈ S_old, (u + r_old i) ^ (d i) := Finset.prod_pos fun i hi =>
        Real.rpow_pos_of_pos (by linarith [(hpos_old i (Finset.mem_filter.mp hi).2).1]) _
      have hden_ne : u ^ Sk'm * u ^ d ik' * ∏ i ∈ S_old, (u + r_old i) ^ (d i) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hu _).ne') hP_pos.ne'
      have hden := ((tendsto_const_nhds (x := u ^ Sk'm)).mul hden_fac).mul (tendsto_const_nhds (x := ∏ i ∈ S_old, (u + r_old i) ^ (d i)))
      have hquot := hnum.div hden hden_ne
      rw [show u ^ Sk'm * u ^ d ik' * ∏ i ∈ S_old, (u + r_old i) ^ (d i) =
            u ^ partialD d (k - 1) * ∏ i ∈ S_old, (u + r_old i) ^ (d i) by rw [hden_lim]] at hquot
      exact hquot.congr fun ρ => (hH_split ρ u).symm
    -- Limit (ii): scaled u = τ * ρ gives Htail(r_fam ρ, a_fam ρ, k', τ * ρ) → Φ τ
    have hlim_scaled : ∀ τ : ℝ, 0 < τ →
        Tendsto (fun ρ : ℝ => Htail d (r_fam ρ) (a_fam ρ) k' (τ * ρ)) (𝓝[>] 0) (𝓝 (Φ τ)) := by
      intro τ hτ
      let ufn : ℝ → ℝ := fun ρ =>
        Dfn ρ * Real.log (1 + τ) + ∑ i ∈ S_old, a_old i * Real.log (1 + τ * ρ / r_old i)
      have hu_pos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ufn ρ := by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        have hρp : 0 < ρ := hρ
        have h1 : 0 < Dfn ρ * Real.log (1 + τ) :=
          mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hρp _)) (Real.log_pos (by linarith))
        have h2 : 0 ≤ ∑ i ∈ S_old, a_old i * Real.log (1 + τ * ρ / r_old i) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (hpos_old i (Finset.mem_filter.mp hi).2).2.le
            (Real.log_nonneg (by have hri := (hpos_old i (Finset.mem_filter.mp hi).2).1; linarith [div_pos (mul_pos hτ hρp) hri]))
        linarith
      have hu_div_lim : Tendsto (fun ρ : ℝ => ufn ρ / Dfn ρ) (𝓝[>] 0) (𝓝 (Real.log (1 + τ))) := by
        have hsum_lim : Tendsto (fun ρ : ℝ =>
            ∑ i ∈ S_old, (a_old i / C) * (Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk')) (𝓝[>] 0) (𝓝 0) := by
          have heach : ∀ i ∈ S_old, Tendsto (fun ρ : ℝ =>
              (a_old i / C) * (Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk')) (𝓝[>] 0) (𝓝 0) := by
            intro i hi
            have hri : 0 < r_old i := (hpos_old i (Finset.mem_filter.mp hi).2).1
            have hai : 0 < a_old i := (hpos_old i (Finset.mem_filter.mp hi).2).2
            have hb : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
                0 ≤ Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk' ∧
                Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk' ≤ (τ / r_old i) * ρ ^ (1 - Sk') := by
              filter_upwards [self_mem_nhdsWithin] with ρ hρ
              have hρp : 0 < ρ := hρ
              have hri : 0 < r_old i := (hpos_old i (Finset.mem_filter.mp hi).2).1
              refine ⟨div_nonneg (Real.log_nonneg (by linarith [div_pos (mul_pos hτ hρp) hri])) (Real.rpow_pos_of_pos hρp _).le, ?_⟩
              have hl : Real.log (1 + τ * ρ / r_old i) ≤ τ * ρ / r_old i := by
                linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + τ * ρ / r_old i by positivity)]
              calc
                Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk'
                  ≤ (τ * ρ / r_old i) / ρ ^ Sk' := div_le_div_of_nonneg_right hl (Real.rpow_pos_of_pos hρp _).le
                _ = (τ / r_old i) * (ρ / ρ ^ Sk') := by ring
                _ = (τ / r_old i) * ρ ^ (1 - Sk') := by rw [Real.rpow_sub hρp, Real.rpow_one]
            have hzero : Tendsto (fun ρ : ℝ => (τ / r_old i) * ρ ^ (1 - Sk')) (𝓝[>] 0) (𝓝 0) := by
              have h1 : Tendsto (fun ρ : ℝ => ρ ^ (1 - Sk')) (𝓝[>] 0) (𝓝 0) := by
                exact (by simpa [Real.zero_rpow (by linarith : 1 - Sk' ≠ 0)] using
                  (Real.continuousAt_rpow_const (0 : ℝ) (1 - Sk') (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds)
              simpa using h1.const_mul (τ / r_old i)
            have hq := squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hzero
            simpa using hq.const_mul (a_old i / C)
          simpa using tendsto_finsetSum S_old heach
        have htot : Tendsto (fun ρ : ℝ => Real.log (1 + τ) +
            ∑ i ∈ S_old, (a_old i / C) * (Real.log (1 + τ * ρ / r_old i) / ρ ^ Sk'))
            (𝓝[>] 0) (𝓝 (Real.log (1 + τ))) := by
          simpa using tendsto_const_nhds.add hsum_lim
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        have hDp : Dfn ρ ≠ 0 := mul_ne_zero hC_pos.ne' (Real.rpow_pos_of_pos hρ _).ne'
        dsimp [ufn, Dfn]
        rw [add_div, mul_div_cancel_left₀ _ (by exact hDp), Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
      have hD_lim : Tendsto Dfn (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ρ : ℝ => ρ ^ Sk') (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow hSk'_pos.ne'] using
            (Real.continuousAt_rpow_const 0 _ (Or.inr hSk'_pos.le)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [Dfn] using h1.const_mul C
      have hu_lim : Tendsto ufn (𝓝[>] 0) (𝓝 0) := by
        have h := hD_lim.mul hu_div_lim
        rw [zero_mul] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ hρ
        have hDp : Dfn ρ ≠ 0 := mul_ne_zero hC_pos.ne' (Real.rpow_pos_of_pos hρ _).ne'
        field_simp [hDp]
      have hu_nhdsNE : Tendsto ufn (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ufn hu_lim (hu_pos.mono fun _ h => h.ne')
      have hnum_div : Tendsto (fun ρ : ℝ => (1 - Real.exp (-ufn ρ)) / Dfn ρ) (𝓝[>] 0) (𝓝 (Real.log (1 + τ))) := by
        have h := (tendsto_one_sub_exp_neg_div.comp hu_nhdsNE).mul hu_div_lim
        rw [one_mul] at h
        refine h.congr' ?_
        filter_upwards [hu_pos] with ρ hup
        dsimp [Function.comp_def]
        field_simp [hup.ne']
      have hprod_den : Tendsto (fun ρ : ℝ => ∏ i ∈ S_old, (τ * ρ + r_old i) ^ (d i)) (𝓝[>] 0) (𝓝 C) := by
        have heach : ∀ i ∈ S_old, Tendsto (fun ρ : ℝ => (τ * ρ + r_old i) ^ (d i)) (𝓝[>] 0) (𝓝 ((r_old i) ^ (d i))) := by
          intro i hi
          have hri : 0 < r_old i := (hpos_old i (Finset.mem_filter.mp hi).2).1
          have hc : ContinuousAt (fun ρ : ℝ => (τ * ρ + r_old i) ^ (d i)) 0 :=
            (((continuous_const.mul continuous_id).add continuous_const).continuousAt).rpow_const
              (Or.inl (by dsimp; linarith))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa [C] using tendsto_finsetProd S_old heach
      have hden_div : Tendsto (fun ρ : ℝ =>
          τ ^ Sk'm * (1 + τ) ^ d ik' * (∏ i ∈ S_old, (τ * ρ + r_old i) ^ (d i)) / C)
          (𝓝[>] 0) (𝓝 (τ ^ Sk'm * (1 + τ) ^ d ik')) := by
        have h := (((tendsto_const_nhds (x := τ ^ Sk'm * (1 + τ) ^ d ik')).mul hprod_den).div_const C)
        simpa [mul_div_cancel_right₀ _ hC_pos.ne'] using h
      have hquot := hnum_div.div hden_div
        (mul_ne_zero (Real.rpow_pos_of_pos hτ _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne')
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρp : 0 < ρ := hρ
      rw [hH_split ρ (τ * ρ)]
      have hexp_eq : Real.exp (-ufn ρ) =
          (1 + τ * ρ / ρ) ^ (-Dfn ρ) * ∏ i ∈ S_old, (1 + τ * ρ / r_old i) ^ (-a_old i) := by
        rw [show τ * ρ / ρ = τ by field_simp [hρp.ne']]
        dsimp [ufn]
        rw [show -(Dfn ρ * Real.log (1 + τ) + ∑ i ∈ S_old, a_old i * Real.log (1 + τ * ρ / r_old i)) =
              Real.log (1 + τ) * (-Dfn ρ) + ∑ i ∈ S_old, Real.log (1 + τ * ρ / r_old i) * (-a_old i) by
                rw [neg_add, ← Finset.sum_neg_distrib]; congr 1; · ring
                · refine Finset.sum_congr rfl fun i _ => by ring,
            Real.exp_add, Real.exp_sum, ← Real.rpow_def_of_pos (show 0 < 1 + τ by linarith)]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hri : 0 < r_old i := (hpos_old i (Finset.mem_filter.mp hi).2).1
        rw [← Real.rpow_def_of_pos (by positivity)]
      have hden_eq : (τ * ρ) ^ Sk'm * (τ * ρ + ρ) ^ d ik' =
          ρ ^ Sk' * (τ ^ Sk'm * (1 + τ) ^ d ik') := by
        rw [show τ * ρ + ρ = (1 + τ) * ρ by ring,
            Real.mul_rpow hτ.le hρp.le, Real.mul_rpow (by linarith) hρp.le, hSk'_eq,
            Real.rpow_add hρp]
        ring
      rw [← hexp_eq, hden_eq]
      dsimp [Dfn]
      have hPd_pos : 0 < ∏ i ∈ S_old, (τ * ρ + r_old i) ^ (d i) :=
        Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (by have := (hpos_old i (Finset.mem_filter.mp hi).2).1; linarith [mul_pos hτ hρp]) _
      field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hρp Sk').ne',
                  (Real.rpow_pos_of_pos hτ Sk'm).ne',
                  (Real.rpow_pos_of_pos (show 0 < 1 + τ by linarith) (d ik')).ne',
                  hPd_pos.ne']
    -- Combine all 2*q + 5 eventual inequalities to choose ρ > 0
    have hev_c : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Htail d (r_fam ρ) (a_fam ρ) k' (c * ρ) < 1 / 8 :=
      (hlim_scaled c hc0).eventually (gt_mem_nhds (by linarith : Φ c < 1 / 8))
    have hev_1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (1 / 8 : ℝ) < Htail d (r_fam ρ) (a_fam ρ) k' ρ := by
      have := (hlim_scaled 1 zero_lt_one).eventually (lt_mem_nhds hΦ_one)
      simpa using this
    have hev_old : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ m : Fin (2 * q + 3),
        0 < (-1 : ℝ) ^ (m.val + 1) * (Htail d (r_fam ρ) (a_fam ρ) k' (t_old m) - 1 / 8) := by
      rw [Filter.eventually_all]
      intro m
      have htm_pos : 0 < t_old m := lt_of_lt_of_le ht0_old (htmono_old.monotone (Fin.zero_le m))
      have hlt_m : Tendsto (fun ρ : ℝ => (-1 : ℝ) ^ (m.val + 1) * (Htail d (r_fam ρ) (a_fam ρ) k' (t_old m) - 1 / 8))
          (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (m.val + 1) * (Htail d r_old a_old k (t_old m) - 1 / 8))) :=
        ((hlim_fixed (t_old m) htm_pos).sub tendsto_const_nhds).const_mul _
      exact hlt_m.eventually (lt_mem_nhds (hsgn_old m))
    have hev_lt : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < t_old 0 := by filter_upwards [Ioo_mem_nhdsGT ht0_old] with _ h; exact h.2
    rcases ((((hev_c.and hev_1).and hev_old).and hev_lt).and self_mem_nhdsWithin).exists with
      ⟨ρ, ⟨⟨⟨hHc, hH1⟩, hHold⟩, hρ_lt⟩, hρp⟩
    let t_new : Fin (2 * (q + 1) + 3) → ℝ := fun m =>
      if h0 : m.val = 0 then c * ρ
      else if h1 : m.val = 1 then ρ
      else t_old ⟨m.val - 2, by have := m.isLt; omega⟩
    have ht_new_0 : 0 < t_new 0 := by simp [t_new, mul_pos hc0 hρp]
    have ht_new_mono : StrictMono t_new := by
      intro i j hij
      dsimp only [t_new]
      split_ifs with hi0 hj0 hj1 hj0 hi1 hj1
      · omega
      · nlinarith
      · calc c * ρ < ρ := by nlinarith
          _ < t_old 0 := hρ_lt
          _ ≤ t_old ⟨j.val - 2, by have := j.isLt; omega⟩ := htmono_old.monotone (Fin.zero_le _)
      · omega
      · omega
      · exact lt_of_lt_of_le hρ_lt (htmono_old.monotone (Fin.zero_le _))
      · omega
      · omega
      · exact htmono_old (show (⟨i.val - 2, by have := i.isLt; omega⟩ : Fin (2 * q + 3)) < ⟨j.val - 2, by have := j.isLt; omega⟩ by simp only [Fin.lt_def]; have : i.val < j.val := hij; omega)
    refine ⟨r_fam ρ, a_fam ρ, t_new, ?_, ht_new_0, ht_new_mono, ?_⟩
    · intro i hi
      by_cases heq : i = ik'
      · subst heq; simp only [r_fam, a_fam, ↓reduceIte]
        exact ⟨hρp, mul_pos hC_pos (Real.rpow_pos_of_pos hρp _)⟩
      · simp only [r_fam, a_fam, heq, ↓reduceIte]
        have hi_old : k ≤ i.val := by have : i.val ≠ k' := fun h => heq (Fin.ext h); omega
        exact hpos_old i hi_old
    · intro m
      dsimp only [t_new]
      split_ifs with h0 h1
      · rw [h0]; simp only [zero_add, pow_one]; linarith
      · rw [h1]; norm_num; linarith
      · have hm2 : m.val = (m.val - 2) + 2 := by omega
        have hpow : (-1 : ℝ) ^ (m.val + 1) = (-1 : ℝ) ^ ((m.val - 2) + 1) := by
          rw [show m.val + 1 = ((m.val - 2) + 1) + 2 by omega, pow_add]; norm_num
        rw [hpow]
        exact hHold ⟨m.val - 2, by have := m.isLt; omega⟩


/-- Abstract helper: prepend 3 strictly ordered points `t0 < t1 < t2 < t_tail 0` with signs `+, -, +`
before an alternating sequence `t_tail` starting with sign `-`. -/
lemma prepend3_roots {m k : ℕ} (t0 t1 t2 : ℝ) (t_tail : Fin m → ℝ) (f : ℝ → ℝ)
    (hm : 0 < m) (hmk : m + 3 = k + 1)
    (ht0pos : 0 < t0)
    (ht01 : t0 < t1) (ht12 : t1 < t2) (ht2t : t2 < t_tail ⟨0, hm⟩)
    (htmono : StrictMono t_tail)
    (h0 : 0 < f t0) (h1 : f t1 < 0) (h2 : 0 < f t2)
    (htail : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (j.val + 1) * f (t_tail j))
    (hcont : ∀ u : ℝ, 0 ≤ u → ContinuousAt f u) :
    ∃ S : Finset ℝ, S.card = k ∧ ∀ u ∈ S, 0 < u ∧ f u = 0 := by
  let t_all : Fin (k + 1) → ℝ := fun i =>
    if h0' : i.val = 0 then t0
    else if h1' : i.val = 1 then t1
    else if h2' : i.val = 2 then t2
    else t_tail ⟨i.val - 3, by omega⟩
  have ht_all_0 : t_all 0 = t0 := by simp [t_all]
  have ht_all_mono : StrictMono t_all := by
    intro i j hij
    rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩
    have hab : a < b := hij
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b
    · omega
    · simpa [t_all] using ht01
    · simpa [t_all] using lt_trans ht01 ht12
    · simpa [t_all] using lt_of_lt_of_le (lt_trans (lt_trans ht01 ht12) ht2t)
        (htmono.monotone (show (⟨0, hm⟩ : Fin m) ≤ ⟨b, by omega⟩ from Nat.zero_le _))
    · omega
    · omega
    · simpa [t_all] using ht12
    · simpa [t_all] using lt_of_lt_of_le (lt_trans ht12 ht2t)
        (htmono.monotone (show (⟨0, hm⟩ : Fin m) ≤ ⟨b, by omega⟩ from Nat.zero_le _))
    · omega
    · omega
    · omega
    · simpa [t_all] using lt_of_lt_of_le ht2t
        (htmono.monotone (show (⟨0, hm⟩ : Fin m) ≤ ⟨b, by omega⟩ from Nat.zero_le _))
    · omega
    · omega
    · omega
    · change t_tail ⟨a, by omega⟩ < t_tail ⟨b, by omega⟩
      exact htmono (show (⟨a, by omega⟩ : Fin m) < ⟨b, by omega⟩ from
        Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hab)))
  have ht_all_sgn : ∀ i : Fin (k + 1), 0 < (-1 : ℝ) ^ i.val * f (t_all i) := by
    intro i
    rcases i with ⟨a, ha⟩
    rcases a with _ | _ | _ | a
    · simp only [t_all, ↓reduceDIte, pow_zero, one_mul]; exact h0
    · simp only [t_all, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]; norm_num; linarith
    · simp only [t_all, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
      norm_num; exact h2
    · change 0 < (-1 : ℝ) ^ (a + 3) * f (t_tail ⟨a, by omega⟩)
      have hpow : (-1 : ℝ) ^ (a + 3) = (-1 : ℝ) ^ (a + 1) := by
        rw [show a + 3 = (a + 1) + 2 by omega, pow_add]; norm_num
      rw [hpow]
      exact htail ⟨a, by omega⟩
  have hcont_all : ContinuousOn f (Icc (t_all 0) (t_all ⟨k, Nat.lt_succ_self k⟩)) :=
    fun u hu => (hcont u (by rw [ht_all_0] at hu; linarith [hu.1])).continuousWithinAt
  rcases exists_finset_roots_of_alternating ht_all_mono hcont_all ht_all_sgn with ⟨S, hcard, hS⟩
  exact ⟨S, hcard, fun u hu => ⟨by have := (hS u hu).1; rw [ht_all_0] at this; exact lt_trans ht0pos this, (hS u hu).2.2⟩⟩

set_option maxHeartbeats 800000 in
/-- **Theorem C (Unbounded multistationarity for real exponents below threshold 1).**
For every `n ≥ 2` and every positive real vector `d : Fin n → ℝ` with
`∑_{i < n-1} d i < 1` and `d (n-1) = 1`, there exist monotone real exponents `a, b`
(`0 < a i`, `b i = a i + d i`) and positive rates such that network (30) admits at least
`2 * n + 1` distinct positive steady states. -/
theorem theorem_C_unbounded_multistationarity {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℝ)
    (hd_pos : ∀ i, 0 < d i)
    (hS : (∑ i : Fin n, if i.val + 1 < n then d i else 0) < 1)
    (hd_last : d ⟨n - 1, by omega⟩ = 1) :
    ∃ (M : RealModel n) (T : Finset (Fin n → ℝ)),
      (∀ i, 0 < M.a i) ∧
      (∀ i, M.d i = d i) ∧
      T.card = 2 * n + 1 ∧
      ∀ x ∈ T, M.steady x := by
  rcases theorem_C_induction hn d hd_pos hS hd_last (n - 2) le_rfl with
    ⟨r_tail, a_tail, t_tail, hpos_tail, ht0_tail, htmono_tail, hsgn_tail⟩
  have hk_eq : n - 1 - (n - 2) = 1 := by omega
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 1 ≤ i.val)
  let i0 : Fin n := ⟨0, by omega⟩
  have hS0_eq : partialD d (1 - 1) = d i0 := by
    simp only [Nat.sub_self, partialD, Nat.le_zero]
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hS1_split : (Finset.univ : Finset (Fin n)) = insert i0 S1 := by
    ext i; simp only [Finset.mem_univ, true_iff, Finset.mem_insert, S1, Finset.mem_filter, true_and, Fin.ext_iff, i0]
    omega
  have hi0_not_S1 : i0 ∉ S1 := by simp [S1, i0]
  have hpos1 : ∀ i ∈ S1, 0 < r_tail i ∧ 0 < a_tail i := fun i hi =>
    hpos_tail i (by have := (Finset.mem_filter.mp hi).2; omega)
  have hH1_eq : ∀ u : ℝ,
      Htail d r_tail a_tail 1 u =
      (1 - ∏ i ∈ S1, (1 + u / r_tail i) ^ (-a_tail i)) /
        (u ^ d i0 * ∏ i ∈ S1, (u + r_tail i) ^ (d i)) := by
    intro u; dsimp [Htail]; rw [hS0_eq]
  -- Choose β > 0 preserving all 2*n - 1 strict inequalities
  let Hβ : ℝ → ℝ → ℝ := fun β u =>
    (1 - Real.exp (-β) * ∏ i ∈ S1, (1 + u / r_tail i) ^ (-a_tail i)) /
      (u ^ d i0 * ∏ i ∈ S1, (u + r_tail i) ^ (d i))
  have hev_β : ∀ᶠ β : ℝ in 𝓝[>] 0, ∀ m : Fin (2 * (n - 2) + 3),
      0 < (-1 : ℝ) ^ (m.val + 1) * (Hβ β (t_tail m) - 1 / 8) := by
    rw [Filter.eventually_all]
    intro m
    have hlim : Tendsto (fun β : ℝ => (-1 : ℝ) ^ (m.val + 1) * (Hβ β (t_tail m) - 1 / 8))
        (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (m.val + 1) * (Htail d r_tail a_tail 1 (t_tail m) - 1 / 8))) := by
      rw [hH1_eq]
      have he : Tendsto (fun β : ℝ => Real.exp (-β)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.comp continuous_neg).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
      have hnum : Tendsto (fun β : ℝ => 1 - Real.exp (-β) * ∏ i ∈ S1, (1 + t_tail m / r_tail i) ^ (-a_tail i))
          (𝓝[>] 0) (𝓝 (1 - ∏ i ∈ S1, (1 + t_tail m / r_tail i) ^ (-a_tail i))) := by
        simpa using tendsto_const_nhds.sub (he.mul tendsto_const_nhds)
      exact ((hnum.div_const _).sub tendsto_const_nhds).const_mul _
    exact hlim.eventually (lt_mem_nhds (by simpa [hk_eq] using hsgn_tail m))
  rcases (hev_β.and self_mem_nhdsWithin).exists with ⟨β, hβ_sgn, hβ_pos⟩
  -- Define family in η > 0 with r₀ = exp(-β / η), t₁ = r₀ / η, t₂ = sqrt(r₀), a₀ = 1 + η
  let r0 : ℝ → ℝ := fun η => Real.exp (-β / η)
  let t1 : ℝ → ℝ := fun η => r0 η / η
  let t2 : ℝ → ℝ := fun η => Real.sqrt (r0 η)
  let r_full : ℝ → Fin n → ℝ := fun η i => if i = i0 then r0 η else r_tail i
  let a_full : ℝ → Fin n → ℝ := fun η i => if i = i0 then 1 + η else a_tail i
  let P_fn : ℝ → ℝ → ℝ := fun η u => u / ∏ i : Fin n, (u + r_full η i) ^ (a_full η i)
  let D_fn : ℝ → ℝ → ℝ := fun η u => ∏ i : Fin n, (u + r_full η i) ^ (d i)
  let Q0 : ℝ → ℝ → ℝ := fun η u => u / (u + r0 η) ^ (1 + η)
  let l1_fn : ℝ → ℝ := fun η => P_fn η (t1 η)
  let Hrel : ℝ → ℝ → ℝ := fun η u => (1 - P_fn η u / l1_fn η) / D_fn η u - 1 / 8
  have hr0_pos : ∀ η, 0 < r0 η := fun η => Real.exp_pos _
  have ht1_pos : ∀ η, 0 < η → 0 < t1 η := fun η hη => div_pos (hr0_pos η) hη
  have ht2_pos : ∀ η, 0 < t2 η := fun η => Real.sqrt_pos.mpr (hr0_pos η)
  have hQ0_split : ∀ η u : ℝ,
      P_fn η u = Q0 η u / ∏ i ∈ S1, (u + r_tail i) ^ (a_tail i) := by
    intro η u
    dsimp [P_fn, Q0]
    rw [hS1_split, Finset.prod_insert hi0_not_S1]
    have hp : ∏ i ∈ S1, (u + r_full η i) ^ (a_full η i) = ∏ i ∈ S1, (u + r_tail i) ^ (a_tail i) :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ i0 := fun h => hi0_not_S1 (h ▸ hi)
        simp [r_full, a_full, hne]
    rw [hp]; simp only [r_full, a_full, ↓reduceIte, div_div]
  have hD_split : ∀ η u : ℝ,
      D_fn η u = (u + r0 η) ^ (d i0) * ∏ i ∈ S1, (u + r_tail i) ^ (d i) := by
    intro η u
    dsimp [D_fn]
    rw [hS1_split, Finset.prod_insert hi0_not_S1]
    have hp : ∏ i ∈ S1, (u + r_full η i) ^ (d i) = ∏ i ∈ S1, (u + r_tail i) ^ (d i) :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ i0 := fun h => hi0_not_S1 (h ▸ hi)
        simp [r_full, hne]
    rw [hp]; simp only [r_full, ↓reduceIte]
  have hratio_eq : ∀ η u : ℝ, 0 < η → 0 ≤ u →
      P_fn η u / l1_fn η =
      (Q0 η u / Q0 η (t1 η)) * ∏ i ∈ S1, ((t1 η + r_tail i) / (u + r_tail i)) ^ (a_tail i) := by
    intro η u hη hu
    dsimp [l1_fn]
    rw [hQ0_split η u, hQ0_split η (t1 η)]
    have hP1 : 0 < ∏ i ∈ S1, (t1 η + r_tail i) ^ (a_tail i) := Finset.prod_pos fun i hi =>
      Real.rpow_pos_of_pos (by linarith [ht1_pos η hη, (hpos1 i hi).1]) _
    have hPu : 0 < ∏ i ∈ S1, (u + r_tail i) ^ (a_tail i) := Finset.prod_pos fun i hi =>
      Real.rpow_pos_of_pos (by linarith [(hpos1 i hi).1]) _
    have hprod_div :
        (∏ i ∈ S1, (t1 η + r_tail i) ^ (a_tail i)) / (∏ i ∈ S1, (u + r_tail i) ^ (a_tail i)) =
        ∏ i ∈ S1, ((t1 η + r_tail i) / (u + r_tail i)) ^ (a_tail i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      exact (Real.div_rpow (by linarith [ht1_pos η hη, (hpos1 i hi).1]) (by linarith [(hpos1 i hi).1]) _).symm
    rw [← hprod_div]
    have hQ1_ne : Q0 η (t1 η) ≠ 0 :=
      (div_pos (ht1_pos η hη) (Real.rpow_pos_of_pos (by linarith [ht1_pos η hη, hr0_pos η]) _)).ne'
    field_simp [hP1.ne', hPu.ne', hQ1_ne]
  -- Basic limits as η → 0⁺
  have ht2_lim : Tendsto t2 (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun η : ℝ => β / η) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hβ_pos tendsto_inv_nhdsGT_zero
    have hr0_lim : Tendsto r0 (𝓝[>] 0) (𝓝 0) := by
      have hneg : Tendsto (fun η : ℝ => -β / η) (𝓝[>] 0) atBot := by
        simpa [neg_div, Function.comp_def] using Filter.tendsto_neg_atTop_atBot.comp hdiv
      exact Real.tendsto_exp_atBot.comp hneg
    simpa [t2, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hr0_lim
  have ht1_lim : Tendsto t1 (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 ≤ t1 η ∧ t1 η ≤ t2 η := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < β ^ 2 / 8 by positivity)] with η hη
      have hηp : 0 < η := hη.1
      have hsqrt : t2 η < η := by
        have harg : 0 < β / (2 * η) := by positivity
        have hquad : (β / (2 * η)) ^ 2 / 2 ≤ Real.exp (β / (2 * η)) := by
          have := Real.sum_le_exp_of_nonneg harg.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpos_q : 0 < (β / (2 * η)) ^ 2 / 2 := by positivity
        have hinv : Real.exp (-(β / (2 * η))) ≤ ((β / (2 * η)) ^ 2 / 2)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hpos_q hquad
        have ht2_eq : t2 η = Real.exp (-(β / (2 * η))) := by
          dsimp [t2, r0]
          rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 1; ring
        have hval : ((β / (2 * η)) ^ 2 / 2)⁻¹ = 8 * η ^ 2 / β ^ 2 := by field_simp [hβ_pos.ne', hηp.ne']; ring
        rw [ht2_eq]
        calc Real.exp (-(β / (2 * η))) ≤ 8 * η ^ 2 / β ^ 2 := by rwa [← hval]
          _ < η := by rw [div_lt_iff₀ (by positivity)]; nlinarith [hη.2]
      refine ⟨(ht1_pos η hηp).le, ?_⟩
      dsimp [t1, t2] at hsqrt ⊢
      rw [div_le_iff₀ hηp]
      have hsq : Real.sqrt (r0 η) * Real.sqrt (r0 η) = r0 η := Real.mul_self_sqrt (hr0_pos η).le
      nlinarith [ht2_pos η]
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ht2_lim
  have ht1_lt_t2 : ∀ᶠ η : ℝ in 𝓝[>] 0, t1 η < t2 η := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < β ^ 2 / 8 by positivity)] with η hη
    have hηp : 0 < η := hη.1
    have harg : 0 < β / (2 * η) := by positivity
    have hquad : (β / (2 * η)) ^ 2 / 2 ≤ Real.exp (β / (2 * η)) := by
      have := Real.sum_le_exp_of_nonneg harg.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have hinv : Real.exp (-(β / (2 * η))) ≤ 8 * η ^ 2 / β ^ 2 := by
      rw [Real.exp_neg]
      have := inv_anti₀ (show 0 < (β / (2 * η)) ^ 2 / 2 by positivity) hquad
      calc (Real.exp (β / (2 * η)))⁻¹ ≤ ((β / (2 * η)) ^ 2 / 2)⁻¹ := this
        _ = 8 * η ^ 2 / β ^ 2 := by field_simp [hβ_pos.ne', hηp.ne']; ring
    have hlt_η : t2 η < η := by
      have ht2_eq : t2 η = Real.exp (-(β / (2 * η))) := by
        rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1; ring
      rw [ht2_eq]
      calc Real.exp (-(β / (2 * η))) ≤ 8 * η ^ 2 / β ^ 2 := hinv
        _ < η := by rw [div_lt_iff₀ (by positivity)]; nlinarith [hη.2]
    dsimp [t1]
    rw [div_lt_iff₀ hηp]
    have hsq : t2 η * t2 η = r0 η := Real.mul_self_sqrt (hr0_pos η).le
    nlinarith [ht2_pos η]
  have hQ0_t1_lim : Tendsto (fun η : ℝ => Q0 η (t1 η)) (𝓝[>] 0) (𝓝 (Real.exp β)) := by
    have h1 : Tendsto (fun η : ℝ => η ^ η) (𝓝[>] 0) (𝓝 1) := tendsto_rpow_self_nhdsGT_zero
    have h2 : Tendsto (fun η : ℝ => (1 + η) ^ (1 + η)) (𝓝[>] 0) (𝓝 1) := by
      have hlog : Tendsto (fun η : ℝ => (1 + η) * Real.log (1 + η)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun η : ℝ => (1 + η) * Real.log (1 + η)) 0 :=
          (continuous_const.add continuous_id).continuousAt.mul
            ((continuous_const.add continuous_id).continuousAt.log (by norm_num))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hexp : Tendsto (fun η : ℝ => Real.exp ((1 + η) * Real.log (1 + η))) (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      rw [Real.rpow_def_of_pos (by have : 0 < η := hη; linarith), mul_comm]
    have htot := (h1.div h2 one_ne_zero).const_mul (Real.exp β)
    rw [div_one, mul_one] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hηp : 0 < η := hη
    have hsum : t1 η + r0 η = r0 η * (1 + η) / η := by dsimp [t1]; field_simp [hηp.ne']
    have hr0_pow : r0 η / (r0 η) ^ (1 + η) = Real.exp β := by
      rw [show (r0 η) ^ (1 + η) = r0 η * (r0 η) ^ η by rw [Real.rpow_add (hr0_pos η), Real.rpow_one],
          div_mul_eq_div_div, div_self (hr0_pos η).ne', one_div, ← Real.rpow_neg (hr0_pos η).le,
          Real.rpow_def_of_pos (hr0_pos η)]
      dsimp [r0]; rw [Real.log_exp]; congr 1; field_simp [hηp.ne']
    dsimp [Q0]
    rw [hsum, Real.div_rpow (mul_pos (hr0_pos η) (by linarith)).le hηp.le,
        Real.mul_rpow (hr0_pos η).le (by linarith),
        Real.rpow_add hηp, Real.rpow_one]
    dsimp [t1]
    rw [← hr0_pow]
    field_simp [hηp.ne', (hr0_pos η).ne', (Real.rpow_pos_of_pos (hr0_pos η) _).ne',
                (Real.rpow_pos_of_pos hηp η).ne',
                (Real.rpow_pos_of_pos (show 0 < 1 + η by linarith) _).ne']
  have hQ0_t2_lim : Tendsto (fun η : ℝ => Q0 η (t2 η)) (𝓝[>] 0) (𝓝 (Real.exp (β / 2))) := by
    have hden : Tendsto (fun η : ℝ => (1 + t2 η) ^ (1 + η)) (𝓝[>] 0) (𝓝 1) := by
      have hlog : Tendsto (fun η : ℝ => (1 + η) * Real.log (1 + t2 η)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η : ℝ => 1 + η) (𝓝[>] 0) (𝓝 1) := by
          have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
          simpa [Pi.add_def] using (tendsto_const_nhds (x := (1 : ℝ))).add hid
        have h2 : Tendsto (fun η : ℝ => Real.log (1 + t2 η)) (𝓝[>] 0) (𝓝 0) := by
          have h1t : Tendsto (fun η : ℝ => 1 + t2 η) (𝓝[>] 0) (𝓝 1) := by simpa [Pi.add_def] using (tendsto_const_nhds (x := (1 : ℝ))).add ht2_lim
          simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1t
        simpa using h1.mul h2
      have hexp := (Real.continuous_exp.tendsto 0).comp hlog
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η _
      dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos (by linarith [ht2_pos η]), mul_comm]
    have htot := (tendsto_const_nhds (x := Real.exp (β / 2))).div hden one_ne_zero
    rw [div_one] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hηp : 0 < η := hη
    have hsum : t2 η + r0 η = t2 η * (1 + t2 η) := by
      dsimp [t2]; rw [mul_add, mul_one, Real.mul_self_sqrt (hr0_pos η).le]
    have hpow : t2 η / (t2 η) ^ (1 + η) = Real.exp (β / 2) := by
      rw [show (t2 η) ^ (1 + η) = t2 η * (t2 η) ^ η by rw [Real.rpow_add (ht2_pos η), Real.rpow_one],
          div_mul_eq_div_div, div_self (ht2_pos η).ne', one_div, ← Real.rpow_neg (ht2_pos η).le,
          Real.rpow_def_of_pos (ht2_pos η)]
      have hl : Real.log (t2 η) = -β / (2 * η) := by
        dsimp [t2, r0]; rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_exp]; ring
      rw [hl]; congr 1; field_simp [hηp.ne']
    dsimp [Q0]
    rw [hsum, Real.mul_rpow (ht2_pos η).le (by linarith [ht2_pos η]), ← hpow]
    field_simp [(ht2_pos η).ne', (Real.rpow_pos_of_pos (ht2_pos η) _).ne',
                (Real.rpow_pos_of_pos (by linarith [ht2_pos η] : 0 < 1 + t2 η) _).ne']
  have hQ0_fixed_lim : ∀ u : ℝ, 0 < u → Tendsto (fun η : ℝ => Q0 η u) (𝓝[>] 0) (𝓝 1) := by
    intro u hu
    have hr0_lim : Tendsto r0 (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hβ_pos tendsto_inv_nhdsGT_zero)).congr fun η => by dsimp only [Function.comp_def]; ring)
    have hlog : Tendsto (fun η : ℝ => (1 + η) * Real.log (u + r0 η)) (𝓝[>] 0) (𝓝 (Real.log u)) := by
      have h1 : Tendsto (fun η : ℝ => 1 + η) (𝓝[>] 0) (𝓝 1) := by
        have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa [Pi.add_def] using (tendsto_const_nhds (x := (1 : ℝ))).add hid
      have h2 : Tendsto (fun η : ℝ => Real.log (u + r0 η)) (𝓝[>] 0) (𝓝 (Real.log u)) :=
        (Real.continuousAt_log hu.ne').tendsto.comp (by simpa using tendsto_const_nhds.add hr0_lim)
      simpa using h1.mul h2
    have hden : Tendsto (fun η : ℝ => (u + r0 η) ^ (1 + η)) (𝓝[>] 0) (𝓝 u) := by
      have hexp := (Real.continuous_exp.tendsto (Real.log u)).comp hlog
      rw [Real.exp_log hu] at hexp
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η _
      dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos (by linarith [hr0_pos η]), mul_comm]
    exact (by simpa [Pi.div_def, div_self hu.ne'] using (tendsto_const_nhds (x := u)).div hden hu.ne')
  -- Eventual inequalities for η > 0
  have hr0_lim : Tendsto r0 (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hβ_pos tendsto_inv_nhdsGT_zero)).congr fun η => by dsimp only [Function.comp_def]; ring)
  have hev_t2_lt : ∀ᶠ η : ℝ in 𝓝[>] 0, t2 η < t_tail 0 :=
    ht2_lim.eventually (gt_mem_nhds ht0_tail)
  have hev_tail : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ m : Fin (2 * (n - 2) + 3),
      0 < (-1 : ℝ) ^ (m.val + 1) * Hrel η (t_tail m) := by
    rw [Filter.eventually_all]
    intro m
    have hu : 0 < t_tail m := lt_of_lt_of_le ht0_tail (htmono_tail.monotone (Fin.zero_le m))
    have hprod_p : Tendsto (fun η : ℝ => ∏ i ∈ S1, ((t1 η + r_tail i) / (t_tail m + r_tail i)) ^ (a_tail i))
        (𝓝[>] 0) (𝓝 (∏ i ∈ S1, (1 + t_tail m / r_tail i) ^ (-a_tail i))) := by
      refine tendsto_finsetProd S1 fun i hi => ?_
      have hri : 0 < r_tail i := (hpos1 i hi).1
      have hlim_b : Tendsto (fun η : ℝ => (t1 η + r_tail i) / (t_tail m + r_tail i))
          (𝓝[>] 0) (𝓝 (r_tail i / (t_tail m + r_tail i))) :=
        ((by simpa [Pi.add_def] using ht1_lim.add (tendsto_const_nhds (x := r_tail i)) : Tendsto (fun η : ℝ => t1 η + r_tail i) (𝓝[>] 0) (𝓝 (r_tail i))).div_const _)
      have hrpow_lim : Tendsto (fun η : ℝ => ((t1 η + r_tail i) / (t_tail m + r_tail i)) ^ (a_tail i))
          (𝓝[>] 0) (𝓝 ((r_tail i / (t_tail m + r_tail i)) ^ (a_tail i))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hri (by linarith)).ne')).tendsto.comp hlim_b
      have heq_b : (r_tail i / (t_tail m + r_tail i)) ^ (a_tail i) = (1 + t_tail m / r_tail i) ^ (-a_tail i) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
            show (1 + t_tail m / r_tail i)⁻¹ = r_tail i / (t_tail m + r_tail i) by field_simp [hri.ne']; ring]
      rwa [heq_b] at hrpow_lim
    have hrat_lim : Tendsto (fun η : ℝ => P_fn η (t_tail m) / l1_fn η) (𝓝[>] 0)
        (𝓝 (Real.exp (-β) * ∏ i ∈ S1, (1 + t_tail m / r_tail i) ^ (-a_tail i))) := by
      have h := ((hQ0_fixed_lim (t_tail m) hu).div hQ0_t1_lim (Real.exp_pos _).ne').mul hprod_p
      rw [one_div, ← Real.exp_neg] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hratio_eq η (t_tail m) hη hu.le).symm
    have hD_lim : Tendsto (fun η : ℝ => D_fn η (t_tail m)) (𝓝[>] 0)
        (𝓝 ((t_tail m) ^ d i0 * ∏ i ∈ S1, (t_tail m + r_tail i) ^ (d i))) := by
      have h1 : Tendsto (fun η : ℝ => (t_tail m + r0 η) ^ (d i0)) (𝓝[>] 0) (𝓝 ((t_tail m) ^ (d i0))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')).tendsto.comp
          (by simpa using tendsto_const_nhds.add hr0_lim)
      exact (h1.mul tendsto_const_nhds).congr fun η => (hD_split η (t_tail m)).symm
    have hD_ne : (t_tail m) ^ d i0 * ∏ i ∈ S1, (t_tail m + r_tail i) ^ (d i) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos hu _).ne'
        (Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (by linarith [(hpos1 i hi).1]) _).ne'
    have hH_lim : Tendsto (fun η : ℝ => (-1 : ℝ) ^ (m.val + 1) * Hrel η (t_tail m))
        (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (m.val + 1) * (Hβ β (t_tail m) - 1 / 8))) :=
      (((tendsto_const_nhds.sub hrat_lim).div hD_lim hD_ne).sub tendsto_const_nhds).const_mul _
    exact hH_lim.eventually (lt_mem_nhds (hβ_sgn m))
  have hev_t2_pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < Hrel η (t2 η) := by
    have hnum_lim : Tendsto (fun η : ℝ => 1 - P_fn η (t2 η) / l1_fn η) (𝓝[>] 0)
        (𝓝 (1 - Real.exp (-(β / 2)))) := by
      have hprod1 : Tendsto (fun η : ℝ => ∏ i ∈ S1, ((t1 η + r_tail i) / (t2 η + r_tail i)) ^ (a_tail i))
          (𝓝[>] 0) (𝓝 1) := by
        have hp1 : Tendsto (fun η : ℝ => ∏ i ∈ S1, ((t1 η + r_tail i) / (t2 η + r_tail i)) ^ (a_tail i)) (𝓝[>] 0) (𝓝 (∏ i ∈ S1, (1 : ℝ))) := by
          refine tendsto_finsetProd S1 fun i hi => ?_
          have hri : 0 < r_tail i := (hpos1 i hi).1
          have hni : Tendsto (fun η : ℝ => t1 η + r_tail i) (𝓝[>] 0) (𝓝 (r_tail i)) := by simpa [Pi.add_def] using ht1_lim.add (tendsto_const_nhds (x := r_tail i))
          have hdi : Tendsto (fun η : ℝ => t2 η + r_tail i) (𝓝[>] 0) (𝓝 (r_tail i)) := by simpa [Pi.add_def] using ht2_lim.add (tendsto_const_nhds (x := r_tail i))
          have hb : Tendsto (fun η : ℝ => (t1 η + r_tail i) / (t2 η + r_tail i)) (𝓝[>] 0) (𝓝 1) := by
            simpa [Pi.div_def, div_self hri.ne'] using hni.div hdi hri.ne'
          simpa [Function.comp_def] using (Real.continuousAt_rpow_const (1 : ℝ) (a_tail i) (Or.inl one_ne_zero)).tendsto.comp hb
        simpa using hp1
      have h := ((hQ0_t2_lim.div hQ0_t1_lim (Real.exp_pos _).ne').mul hprod1)
      rw [← Real.exp_sub, show β / 2 - β = -(β / 2) by ring, mul_one] at h
      refine (tendsto_const_nhds.sub h).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      congr 1; exact (hratio_eq η (t2 η) hη (ht2_pos η).le).symm
    have hD_lim : Tendsto (fun η : ℝ => D_fn η (t2 η)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => (t2 η + r0 η) ^ (d i0)) (𝓝[>] 0) (𝓝 0) := by
        have hsum : Tendsto (fun η : ℝ => t2 η + r0 η) (𝓝[>] 0) (𝓝 0) := by simpa using ht2_lim.add hr0_lim
        simpa [Function.comp_def, Real.zero_rpow (hd_pos i0).ne'] using
          (Real.continuousAt_rpow_const (0 : ℝ) (d i0) (Or.inr (hd_pos i0).le)).tendsto.comp hsum
      have h2 : Tendsto (fun η : ℝ => ∏ i ∈ S1, (t2 η + r_tail i) ^ (d i))
          (𝓝[>] 0) (𝓝 (∏ i ∈ S1, (r_tail i) ^ (d i))) :=
        tendsto_finsetProd S1 fun i hi => by
          have hri : 0 < r_tail i := (hpos1 i hi).1
          have hsi : Tendsto (fun η : ℝ => t2 η + r_tail i) (𝓝[>] 0) (𝓝 (r_tail i)) := by simpa [Pi.add_def] using ht2_lim.add (tendsto_const_nhds (x := r_tail i))
          simpa [Function.comp_def] using (Real.continuousAt_rpow_const (r_tail i) (d i) (Or.inl hri.ne')).tendsto.comp hsi
      simpa using (h1.mul h2).congr fun η => (hD_split η (t2 η)).symm
    have hgap_pos : 0 < 1 - Real.exp (-(β / 2)) := by
      have : Real.exp (-(β / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hD_pos_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < D_fn η (t2 η) := by
      filter_upwards [self_mem_nhdsWithin] with η _
      rw [hD_split]
      exact mul_pos (Real.rpow_pos_of_pos (by linarith [ht2_pos η, hr0_pos η]) _)
        (Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (by linarith [ht2_pos η, (hpos1 i hi).1]) _)
    have hhalf_ev := hnum_lim.eventually (lt_mem_nhds (show (1 - Real.exp (-(β / 2))) / 2 < 1 - Real.exp (-(β / 2)) by linarith))
    have hsmall_ev := hD_lim.eventually (gt_mem_nhds (show 0 < 2 * (1 - Real.exp (-(β / 2))) by linarith))
    filter_upwards [hhalf_ev, hsmall_ev, hD_pos_ev] with η hn hd_lt hd_pos'
    dsimp [Hrel]
    have : (1 / 8 : ℝ) < (1 - P_fn η (t2 η) / l1_fn η) / D_fn η (t2 η) := by
      rw [lt_div_iff₀ hd_pos']; linarith
    linarith
  have hev_0_pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < Hrel η 0 := by
    have hD0_lim : Tendsto (fun η : ℝ => D_fn η 0) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => (0 + r0 η) ^ (d i0)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (hd_pos i0).ne'] using
          (Real.continuousAt_rpow_const (0 : ℝ) (d i0) (Or.inr (hd_pos i0).le)).tendsto.comp (by simpa [Pi.add_def] using (tendsto_const_nhds (x := (0 : ℝ))).add hr0_lim : Tendsto (fun η : ℝ => 0 + r0 η) (𝓝[>] 0) (𝓝 0))
      have h2 := h1.mul (tendsto_const_nhds (x := ∏ i ∈ S1, (0 + r_tail i) ^ (d i)))
      simpa using h2.congr fun η => (hD_split η 0).symm
    have hD0_pos : ∀ η : ℝ, 0 < D_fn η 0 := fun η => by
      rw [hD_split]
      exact mul_pos (Real.rpow_pos_of_pos (by linarith [hr0_pos η]) _)
        (Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (by linarith [(hpos1 i hi).1]) _)
    filter_upwards [hD0_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 8))] with η hd8
    dsimp [Hrel, P_fn]
    simp only [zero_div, sub_zero]
    rw [show 1 / D_fn η 0 - 1 / 8 = (8 - D_fn η 0) / (8 * D_fn η 0) by field_simp [(hD0_pos η).ne']]
    exact div_pos (by linarith) (by linarith [hD0_pos η])
  -- Pick η > 0 satisfying all conditions simultaneously
  rcases (((((ht1_lt_t2.and hev_t2_lt).and hev_tail).and hev_t2_pos).and hev_0_pos).and self_mem_nhdsWithin).exists with
    ⟨η, ⟨⟨⟨⟨ht12, ht2_tail⟩, htail_s⟩, ht2_s⟩, h0_s⟩, hη_pos⟩
  have hl1_pos : 0 < l1_fn η := div_pos (ht1_pos η hη_pos)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by
      by_cases hi : i = i0
      · simp [r_full, hi]; linarith [ht1_pos η hη_pos, hr0_pos η]
      · simp [r_full, hi]; linarith [ht1_pos η hη_pos, (hpos1 i (by
          simp [S1]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega)).1]) _)
  have hr_pos_all : ∀ i : Fin n, 0 < r_full η i := fun i => by
    by_cases hi : i = i0
    · simp [r_full, hi, hr0_pos η]
    · simp [r_full, hi]
      exact (hpos1 i (by simp [S1]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega)).1
  have ha_pos_all : ∀ i : Fin n, 0 < a_full η i := fun i => by
    by_cases hi : i = i0
    · simp [a_full, hi]; linarith
    · simp [a_full, hi]
      exact (hpos1 i (by simp [S1]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega)).2
  -- Continuity of Hrel η on [0, ∞)
  have hcont_H : ∀ u : ℝ, 0 ≤ u → ContinuousAt (Hrel η) u := by
    intro u hu
    have hc_prod : ∀ e : Fin n → ℝ, ContinuousAt (fun x : ℝ => ∏ i : Fin n, (x + r_full η i) ^ (e i)) u := fun e =>
      tendsto_finsetProd Finset.univ fun i _ =>
        ((continuous_id.add continuous_const).continuousAt).rpow_const (Or.inl (by dsimp; linarith [hr_pos_all i]))
    have hP_c : ContinuousAt (P_fn η) u := continuousAt_id.div (hc_prod (a_full η))
      (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by linarith [hr_pos_all i]) _).ne'
    have hD_c : ContinuousAt (D_fn η) u := hc_prod d
    exact (((continuousAt_const.sub (hP_c.div_const (l1_fn η))).div hD_c
      (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by linarith [hr_pos_all i]) _).ne').sub
      continuousAt_const)
  -- Pick t₀ ∈ (0, t₁ η) with Hrel η t₀ > 0 by continuity at 0
  have hev_t0 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < t1 η ∧ 0 < Hrel η u := by
    filter_upwards [Ioo_mem_nhdsGT (ht1_pos η hη_pos),
      ((hcont_H 0 le_rfl).tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0_s)] with u h1 h2
    exact ⟨h1.2, h2⟩
  rcases (hev_t0.and self_mem_nhdsWithin).exists with ⟨t0, ⟨ht01, ht0_s⟩, ht0_pos⟩
  -- Assemble 2*n + 2 strictly ordered points via abstract helper
  have hH1_neg : Hrel η (t1 η) < 0 := by
    have hH1_eq' : Hrel η (t1 η) = -1 / 8 := by
      change (1 - l1_fn η / l1_fn η) / D_fn η (t1 η) - 1 / 8 = -1 / 8
      rw [div_self hl1_pos.ne', sub_self, zero_div, zero_sub]; ring
    rw [hH1_eq']; norm_num
  rcases prepend3_roots (m := 2 * (n - 2) + 3) (k := 2 * n + 1) t0 (t1 η) (t2 η) t_tail (Hrel η)
      (by omega) (by omega) ht0_pos ht01 ht12 ht2_tail htmono_tail ht0_s hH1_neg ht2_s htail_s hcont_H with
    ⟨S, hScard, hS⟩
  -- Build the RealModel n and map S bijectively into its positive steady states!
  let M : RealModel n :=
    { a := a_full η
      b := fun i => a_full η i + d i
      c := d
      κ := fun i => d i * r_full η i
      l₁ := l1_fn η
      l₂ := l1_fn η / 8
      a_nonneg := fun i => (ha_pos_all i).le
      b_nonneg := fun i => by linarith [ha_pos_all i, hd_pos i]
      c_pos := hd_pos
      κ_pos := fun i => mul_pos (hd_pos i) (hr_pos_all i)
      l₁_pos := hl1_pos
      l₂_pos := div_pos hl1_pos (by norm_num) }
  let φ : ℝ → (Fin n → ℝ) := fun u i => u + r_full η i
  have hφ_inj : Function.Injective φ := fun u v huv => by
    have := congrFun huv i0; dsimp [φ] at this; linarith
  refine ⟨M, S.image φ, ha_pos_all, fun i => by dsimp [M, RealModel.d]; ring, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ_inj, hScard]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases hS u hu with ⟨hup, hHz⟩
    refine ⟨fun i => by dsimp [φ]; linarith [hr_pos_all i], fun i => ?_⟩
    have hflux : M.flux (φ u) = u := by
      dsimp [M, RealModel.flux, φ]
      have hA_pos : 0 < ∏ j : Fin n, (u + r_full η j) ^ (a_full η j) :=
        Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (by linarith [hr_pos_all j]) _
      have hD_pos : 0 < D_fn η u :=
        Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (by linarith [hr_pos_all j]) _
      have hB_eq : ∏ j : Fin n, (u + r_full η j) ^ (a_full η j + d j) =
          (∏ j : Fin n, (u + r_full η j) ^ (a_full η j)) * D_fn η u := by
        dsimp [D_fn]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => Real.rpow_add (by linarith [hr_pos_all j]) _ _
      rw [hB_eq]
      dsimp [Hrel, P_fn] at hHz
      have hkey : (1 - u / (∏ j : Fin n, (u + r_full η j) ^ (a_full η j)) / l1_fn η) / D_fn η u = 1 / 8 := by
        linarith
      have hkey2 : l1_fn η * (∏ j : Fin n, (u + r_full η j) ^ (a_full η j)) - u =
          (l1_fn η / 8) * (∏ j : Fin n, (u + r_full η j) ^ (a_full η j)) * D_fn η u := by
        have h1 := (div_eq_iff hD_pos.ne').mp hkey
        field_simp [hA_pos.ne', hl1_pos.ne'] at h1 ⊢
        linarith
      linarith
    rw [hflux]
    dsimp [M, RealModel.d, φ]
    ring

/-- **Theorem B (Sharpness at threshold `1` in minimal dimension `n = 2`).**
For every real `d₀ ∈ (0, 1)`, there exist monotone real exponents `a, b : Fin 2 → ℝ`
with `b 0 - a 0 = d₀` and `b 1 - a 1 = 1` and positive rates admitting at least
`5` distinct positive steady states. -/
theorem theorem_B_sharpness_five_steady_states (d₀ : ℝ) (h0 : 0 < d₀) (h1 : d₀ < 1) :
    ∃ (M : RealModel 2) (T : Finset (Fin 2 → ℝ)),
      (∀ i, 0 < M.a i) ∧
      M.d 0 = d₀ ∧ M.d 1 = 1 ∧
      T.card = 5 ∧
      ∀ x ∈ T, M.steady x := by
  let d : Fin 2 → ℝ := ![d₀, 1]
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i => by fin_cases i <;> simp [d, h0]
  have hS : (∑ i : Fin 2, if i.val + 1 < 2 then d i else 0) < 1 := by
    simp [d, h1]
  rcases theorem_C_unbounded_multistationarity (n := 2) (by norm_num) d hd_pos hS (by simp [d]) with
    ⟨M, T, ha, hd, hcard, hT⟩
  exact ⟨M, T, ha, by simpa [d] using hd 0, by simpa [d] using hd 1, hcard, hT⟩

end FeliuHelmerDichotomy

#print axioms FeliuHelmerDichotomy.sharpness_n1_encard_eq_three
#print axioms FeliuHelmerDichotomy.theorem_B_sharpness_five_steady_states
#print axioms FeliuHelmerDichotomy.theorem_C_unbounded_multistationarity
