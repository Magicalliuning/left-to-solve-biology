import Mathlib
import Statements.«feliu-helmer-one-reversible-reaction-three-steady-states»

/-!
Sharp real-exponent proof of Feliu-Helmer Conjecture 4.1 (network (30)).

Main general theorem (`FeliuHelmerReal.RealModel.steady_finset_card_le_three`):
For every `n : ℕ`, every pair of real exponent vectors `a b : Fin n → ℝ` with
`0 ≤ a i`, `0 ≤ b i`, and `b i = a i ∨ 1 ≤ |b i - a i|`, and every choice of
positive rate constants `l₁, l₂, c i, κ i > 0`, any finite set of positive
steady states of network (30) has cardinality at most `3`.

As a direct corollary, we prove `_root_.Bio.feliu_helmer_one_reversible_reaction_three_steady_states.proof`
matching the exact proposed statement of PR #239 (`a, b : Fin n → ℕ`).
-/

noncomputable section

namespace FeliuHelmerReal

open Set

/-- Differential predicate `G(J)`: `f` is 3-times differentiable on `J` with
`f > 0`, `f' ≥ 0`, `f'' ≥ 0`, and `2 * f'' + t * f''' ≥ 0` on `J`.
Unlike `f''' ≥ 0`, this holds for every real power `(r + s*t)^d` with
`d = 0`, `d ≥ 1`, or `d < 0` (even when `d ∈ (1, 2)` and `f''' < 0`),
and is closed under multiplication on `J ⊆ (0, ∞)`. -/
def GoodD (f f1 f2 f3 : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t) ∧
  (∀ t ∈ J, 0 < f t ∧ 0 ≤ f1 t ∧ 0 ≤ f2 t ∧ 0 ≤ 2 * f2 t + t * f3 t)

lemma GoodD_const {c : ℝ} (hc : 0 < c) (J : Set ℝ) :
    GoodD (fun _ => c) (fun _ => 0) (fun _ => 0) (fun _ => 0) J := by
  refine ⟨fun t _ => ⟨hasDerivAt_const t c, hasDerivAt_const t 0, hasDerivAt_const t 0⟩,
    fun t _ => ⟨hc, le_rfl, le_rfl, by simp⟩⟩

lemma GoodD_mul {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ} {J : Set ℝ}
    (hJpos : ∀ t ∈ J, 0 < t)
    (hf : GoodD f f1 f2 f3 J) (hg : GoodD g g1 g2 g3 J) :
    GoodD (fun t => f t * g t)
      (fun t => f1 t * g t + f t * g1 t)
      (fun t => f2 t * g t + 2 * f1 t * g1 t + f t * g2 t)
      (fun t => f3 t * g t + 3 * f2 t * g1 t + 3 * f1 t * g2 t + f t * g3 t) J := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases hf.1 t ht with ⟨hf0, hf1, hf2⟩
    rcases hg.1 t ht with ⟨hg0, hg1, hg2⟩
    refine ⟨hf0.mul hg0, ?_, ?_⟩
    · exact ((hf1.mul hg0).fun_add (hf0.mul hg1)).congr_deriv (by ring)
    · exact (((hf2.mul hg0).fun_add ((hf1.const_mul 2).mul hg1)).fun_add (hf0.mul hg2)).congr_deriv (by ring)
  · rcases hf.2 t ht with ⟨hf0, hf1, hf2, hfD⟩
    rcases hg.2 t ht with ⟨hg0, hg1, hg2, hgD⟩
    have ht0 : 0 < t := hJpos t ht
    refine ⟨mul_pos hf0 hg0, by positivity, by positivity, ?_⟩
    have hid :
        2 * (f2 t * g t + 2 * f1 t * g1 t + f t * g2 t) +
          t * (f3 t * g t + 3 * f2 t * g1 t + 3 * f1 t * g2 t + f t * g3 t) =
        (2 * f2 t + t * f3 t) * g t + f t * (2 * g2 t + t * g3 t) +
          4 * f1 t * g1 t + 3 * t * (f2 t * g1 t + f1 t * g2 t) := by ring
    rw [hid]
    positivity

lemma GoodD_finset_prod {ι : Type*} (S : Finset ι)
    (F F1 F2 F3 : ι → ℝ → ℝ) {J : Set ℝ}
    (hJpos : ∀ t ∈ J, 0 < t)
    (hF : ∀ i ∈ S, GoodD (F i) (F1 i) (F2 i) (F3 i) J) :
    ∃ p1 p2 p3, GoodD (fun t => ∏ i ∈ S, F i t) p1 p2 p3 J := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
    simpa using GoodD_const zero_lt_one J
  | @insert a s ha ih =>
    rcases ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) with ⟨p1, p2, p3, hp⟩
    have ha' := hF a (Finset.mem_insert_self a s)
    have hmul := GoodD_mul hJpos ha' hp
    have hfun : (fun t : ℝ => F a t * ∏ i ∈ s, F i t) = (fun t : ℝ => ∏ i ∈ insert a s, F i t) :=
      funext fun t => (Finset.prod_insert (f := fun i => F i t) ha).symm
    rw [hfun] at hmul
    exact ⟨_, _, _, hmul⟩

lemma hasDerivAt_affine (r s t : ℝ) : HasDerivAt (fun u => r + s * u) s t := by
  have h1 : HasDerivAt (fun u => s * u) (s * 1) t := (hasDerivAt_id t).const_mul s
  exact ((hasDerivAt_const t r).fun_add h1).congr_deriv (by ring)

lemma GoodD_affine_rpow {d r c : ℝ} {J : Set ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hd : d = 0 ∨ 1 ≤ d ∨ d < 0)
    (hJpos : ∀ t ∈ J, 0 < t)
    (hJx : ∀ t ∈ J, 0 < r + (d / c) * t) :
    let s := d / c
    GoodD
      (fun t => (r + s * t) ^ d)
      (fun t => d * s * (r + s * t) ^ (d - 1))
      (fun t => d * (d - 1) * s ^ 2 * (r + s * t) ^ (d - 2))
      (fun t => d * (d - 1) * (d - 2) * s ^ 3 * (r + s * t) ^ (d - 3)) J := by
  intro s
  have hpow : ∀ (e t : ℝ), 0 < r + s * t →
      HasDerivAt (fun u => (r + s * u) ^ e) (e * s * (r + s * t) ^ (e - 1)) t := by
    intro e t hx
    exact ((hasDerivAt_affine r s t).rpow_const (Or.inl hx.ne')).congr_deriv (by ring)
  have hds : 0 ≤ d * s := by
    dsimp [s]
    have : d * (d / c) = d ^ 2 / c := by ring
    rw [this]; exact div_nonneg (sq_nonneg d) hc.le
  have hdd1 : 0 ≤ d * (d - 1) := by
    rcases hd with rfl | h1 | h0
    · simp
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos h0.le (by linarith)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hx := hJx t ht
    refine ⟨hpow d t hx, ?_, ?_⟩
    · exact ((hpow (d - 1) t hx).const_mul (d * s)).congr_deriv (by rw [show d - 1 - 1 = d - 2 by ring]; ring)
    · exact ((hpow (d - 2) t hx).const_mul (d * (d - 1) * s ^ 2)).congr_deriv (by rw [show d - 2 - 1 = d - 3 by ring]; ring)
  · have hx := hJx t ht
    have ht0 := hJpos t ht
    refine ⟨Real.rpow_pos_of_pos hx d, ?_, ?_, ?_⟩
    · exact mul_nonneg hds (Real.rpow_pos_of_pos hx (d - 1)).le
    · exact mul_nonneg (mul_nonneg hdd1 (sq_nonneg s)) (Real.rpow_pos_of_pos hx (d - 2)).le
    · have hrel : (r + s * t) ^ (d - 2) = (r + s * t) ^ (d - 3) * (r + s * t) := by
        rw [← Real.rpow_add_one hx.ne']; congr 1; ring
      have hid :
          2 * (d * (d - 1) * s ^ 2 * (r + s * t) ^ (d - 2)) +
            t * (d * (d - 1) * (d - 2) * s ^ 3 * (r + s * t) ^ (d - 3)) =
          d * (d - 1) * s ^ 2 * (r + s * t) ^ (d - 3) * (2 * r + d * s * t) := by
        rw [hrel]; ring
      rw [hid]
      have hfactor : 0 ≤ 2 * r + d * s * t := by nlinarith
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hdd1 (sq_nonneg s)) (Real.rpow_pos_of_pos hx (d - 3)).le)
        hfactor

/-- At most 3 roots on a convex set `J ⊆ (0, ∞)` when `h = t * ψ'` has strictly decreasing `h'`. -/
lemma card_le_three_of_strictAntiOn_hDeriv {J : Set ℝ} {ψ h h1 : ℝ → ℝ}
    (hJpos : ∀ t ∈ J, 0 < t)
    (hψ : ∀ t ∈ J, HasDerivAt ψ (h t / t) t)
    (hh : ∀ t ∈ J, HasDerivAt h (h1 t) t)
    (hanti : StrictAntiOn h1 J)
    (hconv : Convex ℝ J)
    (S : Finset ℝ) (hSJ : ∀ t ∈ S, t ∈ J) (hzero : ∀ t ∈ S, ψ t = 0) :
    S.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let L := S.sort (· ≤ ·)
  have hlen : 4 ≤ L.length := by
    have : L.length = S.card := Finset.length_sort (· ≤ ·)
    omega
  have hsorted : L.Pairwise (· < ·) := by
    have h1 := S.pairwise_sort (· ≤ ·)
    have hnd := S.sort_nodup (· ≤ ·)
    exact (h1.and hnd).imp fun p => lt_of_le_of_ne p.1 p.2
  have hmem : ∀ (k : ℕ) (hk : k < L.length), L[k] ∈ J := fun k hk =>
    hSJ _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk))
  have hz : ∀ (k : ℕ) (hk : k < L.length), ψ L[k] = 0 := fun k hk =>
    hzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk))
  have hlt : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hsorted _ _ hi hj hij
  have rolle_ψ : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      ∃ u ∈ Ioo L[i] L[j], u ∈ J ∧ h u = 0 := by
    intro i j hi hj hij
    have hab : L[i] < L[j] := hlt hi hj hij
    have hsub : Icc L[i] L[j] ⊆ J := hconv.ordConnected.out (hmem i hi) (hmem j hj)
    have hcont : ContinuousOn ψ (Icc L[i] L[j]) := fun t ht =>
      (hψ t (hsub ht)).continuousAt.continuousWithinAt
    have heq : ψ L[i] = ψ L[j] := by rw [hz i hi, hz j hj]
    rcases exists_hasDerivAt_eq_zero hab hcont heq
      (fun t ht => hψ t (hsub (Ioo_subset_Icc_self ht))) with ⟨u, hu, hdu⟩
    have huJ : u ∈ J := hsub (Ioo_subset_Icc_self hu)
    refine ⟨u, hu, huJ, ?_⟩
    exact (div_eq_zero_iff.mp hdu).resolve_right (hJpos u huJ).ne'
  rcases rolle_ψ 0 1 (by omega) (by omega) (by omega) with ⟨u0, hu0, hu0J, h0⟩
  rcases rolle_ψ 1 2 (by omega) (by omega) (by omega) with ⟨u1, hu1, hu1J, h1z⟩
  rcases rolle_ψ 2 3 (by omega) (by omega) (by omega) with ⟨u2, hu2, hu2J, h2z⟩
  have hu01 : u0 < u1 := lt_trans hu0.2 hu1.1
  have hu12 : u1 < u2 := lt_trans hu1.2 hu2.1
  have rolle_h : ∀ {a b : ℝ}, a < b → a ∈ J → b ∈ J → h a = 0 → h b = 0 →
      ∃ v ∈ Ioo a b, v ∈ J ∧ h1 v = 0 := by
    intro a b hab haJ hbJ ha hb
    have hsub : Icc a b ⊆ J := hconv.ordConnected.out haJ hbJ
    have hcont : ContinuousOn h (Icc a b) := fun t ht =>
      (hh t (hsub ht)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_zero hab hcont (by rw [ha, hb])
      (fun t ht => hh t (hsub (Ioo_subset_Icc_self ht))) with ⟨v, hv, hdv⟩
    exact ⟨v, hv, hsub (Ioo_subset_Icc_self hv), hdv⟩
  rcases rolle_h hu01 hu0J hu1J h0 h1z with ⟨v0, hv0, hv0J, hv0z⟩
  rcases rolle_h hu12 hu1J hu2J h1z h2z with ⟨v1, hv1, hv1J, hv1z⟩
  have hv01 : v0 < v1 := lt_trans hv0.2 hv1.1
  have hlt_anti : h1 v1 < h1 v0 := hanti hv0J hv1J hv01
  linarith

/-- Real-exponent network (30) data. -/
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
def s {n : ℕ} (M : RealModel n) (i : Fin n) : ℝ := M.d i / M.c i
def r {n : ℕ} (M : RealModel n) (i : Fin n) : ℝ := M.κ i / M.c i
def xLine {n : ℕ} (M : RealModel n) (t : ℝ) (i : Fin n) : ℝ := M.r i + M.s i * t
def flux {n : ℕ} (M : RealModel n) (x : Fin n → ℝ) : ℝ :=
  M.l₁ * (∏ j, (x j) ^ (M.a j)) - M.l₂ * (∏ j, (x j) ^ (M.b j))
def steady {n : ℕ} (M : RealModel n) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, M.d i * M.flux x - M.c i * x i + M.κ i = 0
def domI {n : ℕ} (M : RealModel n) : Set ℝ := {t | ∀ i, 0 < M.xLine t i}
def A {n : ℕ} (M : RealModel n) (t : ℝ) : ℝ := M.l₁ * ∏ i, (M.xLine t i) ^ (M.a i)
def w {n : ℕ} (M : RealModel n) (t : ℝ) : ℝ := (M.l₂ / M.l₁) * ∏ i, (M.xLine t i) ^ (M.d i)
def domJ {n : ℕ} (M : RealModel n) : Set ℝ := {t ∈ M.domI | 0 < t ∧ M.w t < 1}
def fluxRoots {n : ℕ} (M : RealModel n) : Set ℝ := {t ∈ M.domI | M.A t * (1 - M.w t) = t}

def swap {n : ℕ} (M : RealModel n) : RealModel n where
  a := M.b
  b := M.a
  c := M.c
  κ := M.κ
  l₁ := M.l₂
  l₂ := M.l₁
  a_nonneg := M.b_nonneg
  b_nonneg := M.a_nonneg
  c_pos := M.c_pos
  κ_pos := M.κ_pos
  l₁_pos := M.l₂_pos
  l₂_pos := M.l₁_pos

lemma r_pos {n : ℕ} (M : RealModel n) (i : Fin n) : 0 < M.r i := div_pos (M.κ_pos i) (M.c_pos i)

lemma d_mul_s {n : ℕ} (M : RealModel n) (i : Fin n) : M.d i * M.s i = (M.d i) ^ 2 / M.c i := by
  dsimp [s]; ring

lemma d_mul_s_nonneg {n : ℕ} (M : RealModel n) (i : Fin n) : 0 ≤ M.d i * M.s i := by
  rw [M.d_mul_s]; exact div_nonneg (sq_nonneg _) (M.c_pos i).le

lemma d_mul_s_pos {n : ℕ} (M : RealModel n) {i : Fin n} (hi : M.d i ≠ 0) : 0 < M.d i * M.s i := by
  rw [M.d_mul_s]
  exact div_pos (sq_pos_of_ne_zero hi) (M.c_pos i)

lemma zero_mem_domI {n : ℕ} (M : RealModel n) : (0 : ℝ) ∈ M.domI := by
  intro i; simpa [xLine] using M.r_pos i

lemma domI_convex {n : ℕ} (M : RealModel n) : Convex ℝ M.domI := by
  intro t1 ht1 t2 ht2 α β hα hβ hαβ i
  have h1 := ht1 i; have h2 := ht2 i
  have heq : M.xLine (α * t1 + β * t2) i = α * M.xLine t1 i + β * M.xLine t2 i := by
    dsimp [xLine]; linear_combination -M.r i * hαβ
  simp only [smul_eq_mul]
  rw [heq]
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hα1 : α = 1 := by linarith
    simpa [hα1] using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hα h1.le) (mul_pos hβpos h2)

lemma A_pos {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) : 0 < M.A t :=
  mul_pos M.l₁_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) (M.a i))

lemma w_pos {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) : 0 < M.w t :=
  mul_pos (div_pos M.l₂_pos M.l₁_pos)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) (M.d i))

lemma A_mul_w_eq {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) :
    M.A t * M.w t = M.l₂ * ∏ i, (M.xLine t i) ^ (M.b i) := by
  dsimp [A, w]
  have hprod :
      (∏ i : Fin n, (M.xLine t i) ^ (M.a i)) * (∏ i : Fin n, (M.xLine t i) ^ (M.d i)) =
      ∏ i : Fin n, (M.xLine t i) ^ (M.b i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (ht i)]
    congr 1; dsimp [d]; ring
  calc
    M.l₁ * (∏ i, (M.xLine t i) ^ (M.a i)) * ((M.l₂ / M.l₁) * ∏ i, (M.xLine t i) ^ (M.d i))
      = M.l₂ * ((∏ i, (M.xLine t i) ^ (M.a i)) * (∏ i, (M.xLine t i) ^ (M.d i))) := by
          field_simp [M.l₁_pos.ne']
    _ = M.l₂ * ∏ i, (M.xLine t i) ^ (M.b i) := by rw [hprod]

lemma flux_xLine_eq {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) :
    M.flux (M.xLine t) = M.A t * (1 - M.w t) := by
  dsimp [flux]
  rw [mul_sub, mul_one, M.A_mul_w_eq ht]
  rfl

lemma xLine_flux_eq {n : ℕ} (M : RealModel n) {x : Fin n → ℝ} (hx : M.steady x) :
    M.xLine (M.flux x) = x := by
  funext i
  dsimp [xLine, r, s]
  have hi := hx.2 i
  have hc := (M.c_pos i).ne'
  field_simp [hc]
  linarith

lemma flux_mem_fluxRoots {n : ℕ} (M : RealModel n) {x : Fin n → ℝ} (hx : M.steady x) :
    M.flux x ∈ M.fluxRoots := by
  have hxeq := M.xLine_flux_eq hx
  have htI : M.flux x ∈ M.domI := fun i => by rw [hxeq]; exact hx.1 i
  refine ⟨htI, ?_⟩
  rw [← M.flux_xLine_eq htI, hxeq]

lemma steady_card_le_fluxRoots {n : ℕ} (M : RealModel n) (T : Finset (Fin n → ℝ)) (hT : ∀ x ∈ T, M.steady x) :
    ∃ S : Finset ℝ, S.card = T.card ∧ ∀ t ∈ S, t ∈ M.fluxRoots := by
  classical
  refine ⟨T.image M.flux, ?_, ?_⟩
  · refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have := congrArg M.xLine hxy
    rw [M.xLine_flux_eq (hT x hx), M.xLine_flux_eq (hT y hy)] at this
    exact this
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    exact M.flux_mem_fluxRoots (hT x hx)

lemma hasDerivAt_w {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) :
    HasDerivAt M.w (M.w t * ∑ i, M.d i * M.s i / M.xLine t i) t := by
  have hfac : ∀ i : Fin n,
      HasDerivAt (fun u => (M.xLine u i) ^ (M.d i))
        (M.d i * M.s i * (M.xLine t i) ^ (M.d i - 1)) t := by
    intro i
    exact ((hasDerivAt_affine (M.r i) (M.s i) t).rpow_const (Or.inl (ht i).ne')).congr_deriv (by dsimp [xLine]; ring)
  have hprod : HasDerivAt (fun u => ∏ i : Fin n, (M.xLine u i) ^ (M.d i))
      ((∏ i : Fin n, (M.xLine t i) ^ (M.d i)) * ∑ i : Fin n, M.d i * M.s i / M.xLine t i) t := by
    have hp := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun i u => (M.xLine u i) ^ (M.d i))
      (f' := fun i => M.d i * M.s i * (M.xLine t i) ^ (M.d i - 1))
      (fun i _ => hfac i)
    have hp' : HasDerivAt (fun u => ∏ i : Fin n, (M.xLine u i) ^ (M.d i)) _ t :=
      hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp only [Finset.prod_apply])
    refine hp'.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : M.xLine t i ≠ 0 := (ht i).ne'
    have hrel : (M.xLine t i) ^ (M.d i) = (M.xLine t i) ^ (M.d i - 1) * M.xLine t i := by
      rw [← Real.rpow_add_one hxi]; congr 1; ring
    have hprod_split :
        ∏ j : Fin n, (M.xLine t j) ^ (M.d j) =
        (∏ j ∈ Finset.univ.erase i, (M.xLine t j) ^ (M.d j)) * (M.xLine t i) ^ (M.d i) :=
      (Finset.prod_erase_mul Finset.univ (fun j => (M.xLine t j) ^ (M.d j)) (Finset.mem_univ i)).symm
    rw [hprod_split, hrel, smul_eq_mul]
    field_simp [hxi]
  exact (hprod.const_mul (M.l₂ / M.l₁)).congr_deriv (by dsimp [w]; ring)

lemma w_deriv_pos {n : ℕ} (M : RealModel n) {t : ℝ} (ht : t ∈ M.domI) (hne : ∃ i, M.d i ≠ 0) :
    0 < M.w t * ∑ i, M.d i * M.s i / M.xLine t i := by
  rcases hne with ⟨i0, hi0⟩
  refine mul_pos (M.w_pos ht) ?_
  exact Finset.sum_pos'
    (fun i _ => div_nonneg (M.d_mul_s_nonneg i) (ht i).le)
    ⟨i0, Finset.mem_univ i0, div_pos (M.d_mul_s_pos hi0) (ht i0)⟩

lemma strictMonoOn_w {n : ℕ} (M : RealModel n) (hne : ∃ i, M.d i ≠ 0) : StrictMonoOn M.w M.domI :=
  strictMonoOn_of_deriv_pos M.domI_convex
    (fun t ht => (M.hasDerivAt_w ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' : t ∈ M.domI := interior_subset ht
      rw [(M.hasDerivAt_w ht').deriv]
      exact M.w_deriv_pos ht' hne)

lemma domJ_convex {n : ℕ} (M : RealModel n) (hne : ∃ i, M.d i ≠ 0) : Convex ℝ M.domJ := by
  intro t1 ht1 t2 ht2 α β hα hβ hαβ
  have hI : α * t1 + β * t2 ∈ M.domI := M.domI_convex ht1.1 ht2.1 hα hβ hαβ
  have hpos : 0 < α * t1 + β * t2 := by
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · have hα1 : α = 1 := by linarith
      simpa [hα1] using ht1.2.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hα ht1.2.1.le) (mul_pos hβpos ht2.2.1)
  have hwlt : M.w (α * t1 + β * t2) < 1 := by
    have hmax : α * t1 + β * t2 ≤ max t1 t2 := by
      have h1 : t1 ≤ max t1 t2 := le_max_left t1 t2
      have h2 : t2 ≤ max t1 t2 := le_max_right t1 t2
      nlinarith
    have hm_in : max t1 t2 ∈ M.domI := by
      rcases le_total t1 t2 with hle | hle
      · simpa [max_eq_right hle] using ht2.1
      · simpa [max_eq_left hle] using ht1.1
    have hw_max : M.w (max t1 t2) < 1 := by
      rcases le_total t1 t2 with hle | hle
      · simpa [max_eq_right hle] using ht2.2.2
      · simpa [max_eq_left hle] using ht1.2.2
    exact lt_of_le_of_lt ((M.strictMonoOn_w hne).monotoneOn hI hm_in hmax) hw_max
  exact ⟨hI, hpos, hwlt⟩

lemma fluxRoots_subset_domJ {n : ℕ} (M : RealModel n) (hne : ∃ i, M.d i ≠ 0) (hw0 : M.w 0 < 1) :
    M.fluxRoots ⊆ M.domJ := by
  intro t ht
  have hA := M.A_pos ht.1
  have htpos : 0 < t := by
    by_contra hle
    push Not at hle
    have hwle : M.w t ≤ M.w 0 := (M.strictMonoOn_w hne).monotoneOn ht.1 M.zero_mem_domI hle
    have h1mw : 0 < 1 - M.w t := by linarith
    have hprod : 0 < M.A t * (1 - M.w t) := mul_pos hA h1mw
    linarith [ht.2]
  have hwlt : M.w t < 1 := by
    have : 0 < M.A t * (1 - M.w t) := by linarith [ht.2]
    have : 0 < 1 - M.w t := (mul_pos_iff_of_pos_left hA).mp this
    linarith
  exact ⟨ht.1, htpos, hwlt⟩

/-- Core bound in the oriented regime `w(0) < 1` and `d_i > 0 → 1 ≤ d_i` (allowing arbitrary real `d_j < 0`). -/
theorem fluxRoots_finset_card_le_three_of_w0_lt_one {n : ℕ} (M : RealModel n)
    (hne : ∃ i, M.d i ≠ 0) (hw0 : M.w 0 < 1)
    (hgap_pos : ∀ i, 0 < M.d i → 1 ≤ M.d i)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ M.fluxRoots) :
    S.card ≤ 3 := by
  have hSJ : ∀ t ∈ S, t ∈ M.domJ := fun t ht => M.fluxRoots_subset_domJ hne hw0 (hS t ht)
  have hJpos : ∀ t ∈ M.domJ, 0 < t := fun t ht => ht.2.1
  have hgood_factors : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      GoodD
        (fun t => (M.xLine t i) ^ (M.d i))
        (fun t => M.d i * M.s i * (M.xLine t i) ^ (M.d i - 1))
        (fun t => M.d i * (M.d i - 1) * (M.s i) ^ 2 * (M.xLine t i) ^ (M.d i - 2))
        (fun t => M.d i * (M.d i - 1) * (M.d i - 2) * (M.s i) ^ 3 * (M.xLine t i) ^ (M.d i - 3))
        M.domJ := by
    intro i _
    have hdi : M.d i = 0 ∨ 1 ≤ M.d i ∨ M.d i < 0 := by
      rcases lt_trichotomy (M.d i) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl heq
      · exact Or.inr (Or.inl (hgap_pos i hgt))
    exact GoodD_affine_rpow (M.r_pos i) (M.c_pos i) hdi hJpos (fun t ht => ht.1 i)
  rcases GoodD_finset_prod Finset.univ _ _ _ _ hJpos hgood_factors with ⟨p1, p2, p3, hp⟩
  have hconst := GoodD_const (div_pos M.l₂_pos M.l₁_pos) M.domJ
  have hwG := GoodD_mul hJpos hconst hp
  set w1 : ℝ → ℝ := fun t => 0 * (∏ i, (M.xLine t i) ^ (M.d i)) + (M.l₂ / M.l₁) * p1 t
  set w2 : ℝ → ℝ := fun t => 0 * (∏ i, (M.xLine t i) ^ (M.d i)) + 2 * 0 * p1 t + (M.l₂ / M.l₁) * p2 t
  set w3 : ℝ → ℝ := fun t => 0 * (∏ i, (M.xLine t i) ^ (M.d i)) + 3 * 0 * p1 t + 3 * 0 * p2 t + (M.l₂ / M.l₁) * p3 t
  have hw1_eq : ∀ t ∈ M.domJ, w1 t = M.w t * ∑ i, M.d i * M.s i / M.xLine t i := fun t ht =>
    (hwG.1 t ht).1.unique (M.hasDerivAt_w ht.1)
  have hw1_pos : ∀ t ∈ M.domJ, 0 < w1 t := fun t ht => by
    rw [hw1_eq t ht]; exact M.w_deriv_pos ht.1 hne
  let ψ : ℝ → ℝ := fun t =>
    Real.log M.l₁ + (∑ i, M.a i * Real.log (M.xLine t i)) + Real.log (1 - M.w t) - Real.log t
  let φ1 : ℝ → ℝ := fun t => -1 + ∑ i, M.a i * (M.s i * t / M.xLine t i)
  let φ1d : ℝ → ℝ := fun t => ∑ i, M.a i * M.r i * M.s i / (M.xLine t i) ^ 2
  let F : ℝ → ℝ := fun t => t * w1 t / (1 - M.w t)
  let Fd : ℝ → ℝ := fun t => (w1 t + t * w2 t) / (1 - M.w t) + t * (w1 t) ^ 2 / (1 - M.w t) ^ 2
  let h : ℝ → ℝ := fun t => φ1 t - F t
  let h1 : ℝ → ℝ := fun t => φ1d t - Fd t
  have hψ_deriv : ∀ t ∈ M.domJ, HasDerivAt ψ (h t / t) t := by
    intro t ht
    have hxi_ne : ∀ i, M.xLine t i ≠ 0 := fun i => (ht.1 i).ne'
    have h1mw : 0 < 1 - M.w t := sub_pos.mpr ht.2.2
    have ht0 : 0 < t := ht.2.1
    have hsum : HasDerivAt (fun u => ∑ i, M.a i * Real.log (M.xLine u i))
        (∑ i, M.a i * (M.s i / M.xLine t i)) t :=
      HasDerivAt.fun_sum fun i _ =>
        ((hasDerivAt_affine (M.r i) (M.s i) t).log (hxi_ne i)).const_mul (M.a i)
    have hlogw : HasDerivAt (fun u => Real.log (1 - M.w u)) (-w1 t / (1 - M.w t)) t := by
      have hw' : HasDerivAt M.w (w1 t) t := (hwG.1 t ht).1
      exact (((hasDerivAt_const t (1 : ℝ)).fun_sub hw').log h1mw.ne').congr_deriv (by ring)
    have hlogt : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have htot := (((hasDerivAt_const t (Real.log M.l₁)).fun_add hsum).fun_add hlogw).fun_sub hlogt
    refine htot.congr_deriv ?_
    dsimp [h, φ1, F]
    rw [show (∑ i : Fin n, M.a i * (M.s i * t / M.xLine t i)) =
        t * ∑ i : Fin n, M.a i * (M.s i / M.xLine t i) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring]
    field_simp [ht0.ne', h1mw.ne']
    ring
  have hφ1_deriv : ∀ t ∈ M.domJ, HasDerivAt φ1 (φ1d t) t := by
    intro t ht
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun u => M.a i * (M.s i * u / M.xLine u i))
          (M.a i * M.r i * M.s i / (M.xLine t i) ^ 2) t := by
      intro i _
      have hxi : M.xLine t i ≠ 0 := (ht.1 i).ne'
      have hlin := hasDerivAt_affine (M.r i) (M.s i) t
      have hnum : HasDerivAt (fun u => M.s i * u) (M.s i) t :=
        ((hasDerivAt_id t).const_mul (M.s i)).congr_deriv (by ring)
      exact ((hnum.div hlin hxi).const_mul (M.a i)).congr_deriv (by dsimp [xLine]; field_simp [hxi]; ring)
    exact ((hasDerivAt_const t (-1 : ℝ)).fun_add (HasDerivAt.fun_sum hterm)).congr_deriv (by dsimp [φ1d]; ring)
  have hφ1_anti : AntitoneOn φ1d M.domJ := by
    have hderiv : ∀ t ∈ M.domJ, HasDerivAt φ1d
        (∑ i, -2 * M.a i * M.r i * (M.s i) ^ 2 / (M.xLine t i) ^ 3) t := by
      intro t ht
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hxi : M.xLine t i ≠ 0 := (ht.1 i).ne'
      have hsq : HasDerivAt (fun u => (M.xLine u i) ^ 2) (2 * M.xLine t i * M.s i) t :=
        ((hasDerivAt_affine (M.r i) (M.s i) t).pow 2).congr_deriv (by dsimp [xLine]; ring)
      exact ((hasDerivAt_const t (M.a i * M.r i * M.s i)).div hsq (pow_ne_zero 2 hxi)).congr_deriv
        (by field_simp [hxi]; ring)
    refine antitoneOn_of_deriv_nonpos (M.domJ_convex hne)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht' : t ∈ M.domJ := interior_subset ht
    rw [(hderiv t ht').deriv]
    refine Finset.sum_nonpos fun i _ => ?_
    have hden : 0 < (M.xLine t i) ^ 3 := pow_pos (ht'.1 i) 3
    have hnum : 0 ≤ 2 * M.a i * M.r i * (M.s i) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (M.a_nonneg i)) (M.r_pos i).le) (sq_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hF_deriv : ∀ t ∈ M.domJ, HasDerivAt F (Fd t) t := by
    intro t ht
    have h1mw : 0 < 1 - M.w t := sub_pos.mpr ht.2.2
    rcases hwG.1 t ht with ⟨hw0d, hw1d, _⟩
    have hnum : HasDerivAt (fun u => u * w1 u) (w1 t + t * w2 t) t :=
      ((hasDerivAt_id t).mul hw1d).congr_deriv (by simp only [id_eq]; ring)
    have hden : HasDerivAt (fun u => 1 - M.w u) (-w1 t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub hw0d).congr_deriv (by ring)
    exact (hnum.div hden h1mw.ne').congr_deriv (by dsimp [Fd]; field_simp [h1mw.ne']; ring)
  have hF_mono : StrictMonoOn Fd M.domJ := by
    let Fdd : ℝ → ℝ := fun t =>
      ((2 * w2 t + t * w3 t) * (1 - M.w t) ^ 2 +
        (2 * (w1 t) ^ 2 + 3 * t * w1 t * w2 t) * (1 - M.w t) +
        2 * t * (w1 t) ^ 3) / (1 - M.w t) ^ 3
    have hderiv : ∀ t ∈ M.domJ, HasDerivAt Fd (Fdd t) t := by
      intro t ht
      have h1mw : 0 < 1 - M.w t := sub_pos.mpr ht.2.2
      rcases hwG.1 t ht with ⟨hw0d, hw1d, hw2d⟩
      have hE : HasDerivAt (fun u => 1 - M.w u) (-w1 t) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub hw0d).congr_deriv (by ring)
      have hE2 : HasDerivAt (fun u => (1 - M.w u) ^ 2) (-2 * (1 - M.w t) * w1 t) t :=
        (hE.pow 2).congr_deriv (by ring)
      have hn1 : HasDerivAt (fun u => w1 u + u * w2 u) (2 * w2 t + t * w3 t) t :=
        (hw1d.fun_add ((hasDerivAt_id t).mul hw2d)).congr_deriv (by simp only [id_eq]; ring)
      have hn2 : HasDerivAt (fun u => u * (w1 u) ^ 2) ((w1 t) ^ 2 + 2 * t * w1 t * w2 t) t :=
        ((hasDerivAt_id t).mul (hw1d.pow 2)).congr_deriv (by simp only [id_eq, Pi.pow_apply]; ring)
      have ht1 := hn1.div hE h1mw.ne'
      have ht2 := hn2.div hE2 (pow_ne_zero 2 h1mw.ne')
      exact (ht1.fun_add ht2).congr_deriv (by dsimp [Fdd]; field_simp [h1mw.ne']; ring)
    refine strictMonoOn_of_deriv_pos (M.domJ_convex hne)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_)
    have ht' : t ∈ M.domJ := interior_subset ht
    rw [(hderiv t ht').deriv]
    rcases hwG.2 t ht' with ⟨_, _, hw2_nn, hwD_nn⟩
    have h1mw : 0 < 1 - M.w t := sub_pos.mpr ht'.2.2
    have ht0 : 0 < t := ht'.2.1
    have hw1p : 0 < w1 t := hw1_pos t ht'
    have hnum1 : 0 ≤ (2 * w2 t + t * w3 t) * (1 - M.w t) ^ 2 := by positivity
    have hnum2 : 0 ≤ (2 * (w1 t) ^ 2 + 3 * t * w1 t * w2 t) * (1 - M.w t) := by positivity
    have hnum3 : 0 < 2 * t * (w1 t) ^ 3 := by positivity
    exact div_pos (by linarith) (pow_pos h1mw 3)
  have hh_deriv : ∀ t ∈ M.domJ, HasDerivAt h (h1 t) t := fun t ht =>
    (hφ1_deriv t ht).fun_sub (hF_deriv t ht)
  have hh1_anti : StrictAntiOn h1 M.domJ := fun t1 ht1 t2 ht2 hlt => by
    dsimp [h1]
    have ha := hφ1_anti ht1 ht2 hlt.le
    have hf := hF_mono ht1 ht2 hlt
    linarith
  have hψ_zero : ∀ t ∈ S, ψ t = 0 := by
    intro t ht
    have htR := hS t ht
    have htJ := hSJ t ht
    have hA := M.A_pos htR.1
    have h1mw : 0 < 1 - M.w t := sub_pos.mpr htJ.2.2
    have ht0 : 0 < t := htJ.2.1
    have hlogA : Real.log (M.A t) = Real.log M.l₁ + ∑ i, M.a i * Real.log (M.xLine t i) := by
      dsimp [A]
      rw [Real.log_mul M.l₁_pos.ne' (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (htR.1 i) _).ne',
        Real.log_prod fun i _ => (Real.rpow_pos_of_pos (htR.1 i) _).ne']
      congr 1
      refine Finset.sum_congr rfl fun i _ => Real.log_rpow (htR.1 i) (M.a i)
    have hψeq : ψ t = Real.log (M.A t * (1 - M.w t) / t) := by
      rw [Real.log_div (mul_pos hA h1mw).ne' ht0.ne',
        Real.log_mul hA.ne' h1mw.ne', hlogA]
    rw [hψeq, htR.2, div_self ht0.ne', Real.log_one]
  exact card_le_three_of_strictAntiOn_hDeriv hJpos hψ_deriv hh_deriv hh1_anti
    (M.domJ_convex hne) S hSJ hψ_zero

/-- Sharp real-exponent upper bound: if `|b i - a i| ∈ {0} ∪ [1, ∞)` for every `i`,
any finite set of positive steady states of network (30) has cardinality at most `3`. -/
theorem steady_finset_card_le_three {n : ℕ} (M : RealModel n)
    (hgap : ∀ i, M.b i = M.a i ∨ 1 ≤ |M.b i - M.a i|)
    (T : Finset (Fin n → ℝ)) (hT : ∀ x ∈ T, M.steady x) :
    T.card ≤ 3 := by
  by_cases hne : ∃ i, M.d i ≠ 0
  · rcases lt_trichotomy (M.w 0) 1 with hwlt | hweq | hwgt
    · rcases M.steady_card_le_fluxRoots T hT with ⟨S, hScard, hS⟩
      rw [← hScard]
      refine M.fluxRoots_finset_card_le_three_of_w0_lt_one hne hwlt (fun i hi => ?_) S hS
      rcases hgap i with heq | hge
      · exfalso; dsimp [d] at hi; linarith
      · have habs : |M.b i - M.a i| = M.d i := abs_of_pos hi
        rwa [← habs]
    · rcases M.steady_card_le_fluxRoots T hT with ⟨S, hScard, hS⟩
      rw [← hScard]
      have hsub : ∀ t ∈ S, t = 0 := by
        intro t ht
        have htR := hS t ht
        have hA := M.A_pos htR.1
        rcases lt_trichotomy t 0 with hlt | heq | hgt
        · have hwlt : M.w t < M.w 0 := M.strictMonoOn_w hne htR.1 M.zero_mem_domI hlt
          have h1mw : 0 < 1 - M.w t := by linarith
          have hpos : 0 < M.A t * (1 - M.w t) := mul_pos hA h1mw
          linarith [htR.2]
        · exact heq
        · have hwgt : M.w 0 < M.w t := M.strictMonoOn_w hne M.zero_mem_domI htR.1 hgt
          have h1mw : 1 - M.w t < 0 := by linarith
          have hneg : M.A t * (1 - M.w t) < 0 := mul_neg_of_pos_of_neg hA h1mw
          linarith [htR.2]
      have : S ⊆ {0} := fun t ht => Finset.mem_singleton.mpr (hsub t ht)
      exact le_trans (Finset.card_le_card this) (by simp)
    · have hne_sw : ∃ i, M.swap.d i ≠ 0 := by
        rcases hne with ⟨i, hi⟩
        exact ⟨i, by dsimp [swap, d] at hi ⊢; intro h; exact hi (by linarith)⟩
      have hw0_sw : M.swap.w 0 < 1 := by
        have hprod : M.w 0 * M.swap.w 0 = 1 := by
          dsimp [w, swap, d, xLine, r]
          have hp : (∏ i : Fin n, (M.κ i / M.c i) ^ (M.b i - M.a i)) *
              (∏ i : Fin n, (M.κ i / M.c i) ^ (M.a i - M.b i)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun i _ => ?_
            rw [← Real.rpow_add (div_pos (M.κ_pos i) (M.c_pos i))]
            have : M.b i - M.a i + (M.a i - M.b i) = 0 := by ring
            rw [this, Real.rpow_zero]
          have h1 := M.l₁_pos.ne'
          have h2 := M.l₂_pos.ne'
          calc
            M.l₂ / M.l₁ * (∏ i, (M.κ i / M.c i + (M.b i - M.a i) / M.c i * 0) ^ (M.b i - M.a i)) *
              (M.l₁ / M.l₂ * (∏ i, (M.κ i / M.c i + (M.a i - M.b i) / M.c i * 0) ^ (M.a i - M.b i)))
              = (M.l₂ / M.l₁ * (M.l₁ / M.l₂)) *
                ((∏ i, (M.κ i / M.c i) ^ (M.b i - M.a i)) *
                  (∏ i, (M.κ i / M.c i) ^ (M.a i - M.b i))) := by simp only [mul_zero, add_zero]; ring
            _ = 1 := by rw [hp]; field_simp [h1, h2]
        have hpos_sw : 0 < M.swap.w 0 := M.swap.w_pos M.swap.zero_mem_domI
        nlinarith
      have hT_sw : ∀ x ∈ T, M.swap.steady x := by
        intro x hx
        refine ⟨(hT x hx).1, fun i => ?_⟩
        have hi := (hT x hx).2 i
        dsimp [swap, d, flux] at hi ⊢
        linarith
      rcases M.swap.steady_card_le_fluxRoots T hT_sw with ⟨S, hScard, hS⟩
      rw [← hScard]
      refine M.swap.fluxRoots_finset_card_le_three_of_w0_lt_one hne_sw hw0_sw (fun i hi => ?_) S hS
      rcases hgap i with heq | hge
      · exfalso; dsimp [swap, d] at hi; linarith
      · have habs : |M.b i - M.a i| = M.a i - M.b i := by
          rw [abs_sub_comm]
          exact abs_of_pos (by dsimp [swap, d] at hi; exact hi)
        dsimp [swap, d] at hi ⊢
        linarith
  · push Not at hne
    have huniq : ∀ x ∈ T, x = M.r := by
      intro x hx
      funext i
      have hi := (hT x hx).2 i
      rw [hne i, zero_mul, zero_sub] at hi
      dsimp [r]
      exact (eq_div_iff (M.c_pos i).ne').mpr (by linarith)
    have : T ⊆ {M.r} := fun x hx => Finset.mem_singleton.mpr (huniq x hx)
    exact le_trans (Finset.card_le_card this) (by simp)

/-- `encard ≤ 3` (and finiteness) version of `steady_finset_card_le_three`:
for every real-exponent model with `|b i - a i| ∈ {0} ∪ [1, ∞)`, the full set of
positive steady states is finite and has `encard ≤ 3`. -/
theorem steady_finite_and_encard_le_three {n : ℕ} (M : RealModel n)
    (hgap : ∀ i, M.b i = M.a i ∨ 1 ≤ |M.b i - M.a i|) :
    {x | M.steady x}.Finite ∧ {x | M.steady x}.encard ≤ 3 := by
  have hfin : {x | M.steady x}.Finite := by
    by_contra hinf
    rcases Set.Infinite.exists_subset_card_eq hinf 4 with ⟨T, hTsub, hTcard⟩
    have hle := M.steady_finset_card_le_three hgap T (fun x hx => hTsub hx)
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast M.steady_finset_card_le_three hgap hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx)

end RealModel
end FeliuHelmerReal

namespace Bio.feliu_helmer_one_reversible_reaction_three_steady_states

/-- Exact proof of the proposed PR #239 statement, deduced as a 5-line corollary of the
strictly stronger real-exponent theorem `FeliuHelmerReal.RealModel.steady_finset_card_le_three`. -/
theorem proof {n : ℕ} (a b : Fin n → ℕ) (κ c : Fin n → ℝ)
    (hneq : ∀ i, a i ≠ b i) (hκ : ∀ i, 0 < κ i) (hc : ∀ i, 0 < c i)
    (l r : ℝ) (hl : 0 < l) (hr : 0 < r) (T : Finset (Fin n → ℝ))
    (hT : ∀ X ∈ T, (∀ i, 0 < X i) ∧ ∀ i, ((b i : ℝ) - (a i : ℝ)) *
      (l * (∏ j, X j ^ (a j)) - r * (∏ j, X j ^ (b j))) - c i * X i + κ i = 0) :
    T.card ≤ 3 := by
  let M : FeliuHelmerReal.RealModel n :=
    { a := fun i => (a i : ℝ)
      b := fun i => (b i : ℝ)
      c := c
      κ := κ
      l₁ := l
      l₂ := r
      a_nonneg := fun i => Nat.cast_nonneg _
      b_nonneg := fun i => Nat.cast_nonneg _
      c_pos := hc
      κ_pos := hκ
      l₁_pos := hl
      l₂_pos := hr }
  refine M.steady_finset_card_le_three (fun i => ?_) T (fun X hX => ?_)
  · right
    rcases lt_or_gt_of_ne (hneq i) with hlt | hgt
    · have h1 : (a i : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [show M.b i - M.a i = (b i : ℝ) - (a i : ℝ) from rfl, abs_of_nonneg (by linarith)]
      linarith
    · have h1 : (b i : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [show M.b i - M.a i = (b i : ℝ) - (a i : ℝ) from rfl, abs_of_nonpos (by linarith)]
      linarith
  · refine ⟨(hT X hX).1, fun i => ?_⟩
    have hi := (hT X hX).2 i
    simpa [M, FeliuHelmerReal.RealModel.d, FeliuHelmerReal.RealModel.flux, Real.rpow_natCast] using hi

end Bio.feliu_helmer_one_reversible_reaction_three_steady_states
