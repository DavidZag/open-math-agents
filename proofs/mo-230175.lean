import OMAStatements.S_mo_230175
import Mathlib

/-!
# Proof of `mo-230175`

For every integer `n ≥ 2` and real `α ∈ (0, 1/2]`:
1. On `[0, 1]`, `(n - x)^(-α) ≥ n^(-α)`, so
   `∫_0^1 x^(α - 1) (n - x)^(-α) dx ≥ 1 / (α * n^α)`.
2. On each `[j - 1, j]` (`2 ≤ j ≤ n`), `f(x) = x^(α - 1)` is decreasing and `g(x) = (n - x)^(-α)`
   is increasing, so by Chebyshev's integral inequality (via the mean-value point `x₀ ∈ [j-1, j)`):
   `∫_{j-1}^j f g ≤ (∫_{j-1}^j f) (∫_{j-1}^j g) = ((j^α - (j-1)^α)/α) * (((n-j+1)^(1-α) - (n-j)^(1-α))/(1-α))`.
3. Multiplying by `1 / (j^α (j-1)^α)` yields `(1 / α) * a_j * b_j` where
   `a_j = (j-1)^(-α) - j^(-α)` and `b_j = ((n-j+1)^(1-α) - (n-j)^(1-α)) / (1 - α)`.
4. Term-by-term Bernoulli + weighted AM-GM (`α ≤ 1/2`) bounds `a_j * b_j ≤ F(j - 1) - F(j)`
   for `F(k) = (n - k)^(1 - α) / ((n - 1)^(1 - α) * n^α * k^α)`, which telescopes to
   `F(1) - F(n) = 1 / n^α`.
-/

namespace OMA.P_mo_230175

open MeasureTheory Set Finset
open scoped BigOperators

private lemma bernoulli_rpow_le {t p : ℝ} (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 + t) ^ p ≤ 1 + p * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (by linarith : 0 ≤ 1 - p)
    (by linarith : 0 ≤ 1 + t) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

private lemma integrand_eq {n α x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    1 / (x ^ (1 - α) * (n - x) ^ α) = x ^ (α - 1) * (n - x) ^ (-α) := by
  have h1 : x ^ (α - 1) = (x ^ (1 - α))⁻¹ := by
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx0]
  have h2 : (n - x) ^ (-α) = ((n - x) ^ α)⁻¹ := Real.rpow_neg (by linarith) α
  rw [h1, h2, one_div, mul_inv]

private lemma intervalIntegrable_sub_rpow {n α a b : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun x : ℝ => (n - x) ^ (-α)) volume a b := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume (n - b) (n - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_sub_cancel] using (h1.comp_sub_left n).symm

private lemma integral_sub_rpow {n α a b : ℝ} (hα : α < 1) :
    ∫ x in a..b, (n - x) ^ (-α) =
      ((n - a) ^ (1 - α) - (n - b) ^ (1 - α)) / (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-α)) n]
  rw [integral_rpow (Or.inl (by linarith : -1 < -α))]
  have heq : -α + 1 = 1 - α := by ring
  rw [heq]

private lemma rhs_lower_bound {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    1 / (α * (n : ℝ) ^ α) ≤
      ∫ x in (0 : ℝ)..1, 1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h_int_l : IntervalIntegrable (fun x : ℝ => (n : ℝ) ^ (-α) * x ^ (α - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul _
  have h_cont_g : ContinuousOn (fun x : ℝ => ((n : ℝ) - x) ^ (-α)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    have hne : (n : ℝ) - x ≠ 0 := ne_of_gt (by linarith [hx.2, hn_ge2])
    exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hne)).continuousWithinAt
  have h_int_r : IntervalIntegrable (fun x : ℝ => x ^ (α - 1) * ((n : ℝ) - x) ^ (-α)) volume 0 1 := by
    have hf : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
    simpa [mul_comm] using hf.continuousOn_mul h_cont_g
  have h_eq : ∫ x in (0 : ℝ)..1, 1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α) =
      ∫ x in (0 : ℝ)..1, x ^ (α - 1) * ((n : ℝ) - x) ^ (-α) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact integrand_eq hx.1 (by linarith [hx.2, hn_ge2])
  rw [h_eq]
  have h_mono : ∫ x in (0 : ℝ)..1, (n : ℝ) ^ (-α) * x ^ (α - 1) ≤
      ∫ x in (0 : ℝ)..1, x ^ (α - 1) * ((n : ℝ) - x) ^ (-α) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) h_int_l h_int_r fun x hx => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.1 _)
    have hnx_pos : 0 < (n : ℝ) - x := by linarith [hx.2, hn_ge2]
    rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt hnx_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hnx_pos α)
      (Real.rpow_le_rpow (le_of_lt hnx_pos) (by linarith [hx.1]) (le_of_lt hα0))
  have h_eval : ∫ x in (0 : ℝ)..1, (n : ℝ) ^ (-α) * x ^ (α - 1) = 1 / (α * (n : ℝ) ^ α) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < α - 1))]
    have heq : α - 1 + 1 = α := by ring
    rw [heq, Real.one_rpow, Real.zero_rpow (ne_of_gt hα0), sub_zero, Real.rpow_neg (le_of_lt hn_pos)]
    field_simp [ne_of_gt hα0, ne_of_gt (Real.rpow_pos_of_pos hn_pos α)]
  linarith

private lemma chebyshev_step {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∫ x in ((j : ℝ) - 1)..(j : ℝ), 1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α) ≤
      (((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
        ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) := by
  let a : ℝ := (j : ℝ) - 1
  let b : ℝ := (j : ℝ)
  have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = 1 := by dsimp [a, b]; ring
  have hbn : b ≤ (n : ℝ) := by dsimp [b]; exact_mod_cast hjn
  let f : ℝ → ℝ := fun x => x ^ (α - 1)
  let g : ℝ → ℝ := fun x => ((n : ℝ) - x) ^ (-α)
  have hf_cont : ContinuousOn f (Icc a b) := by
    intro x hx
    have hne : x ≠ 0 := ne_of_gt (by linarith [hx.1, ha_pos])
    exact (continuousAt_id.rpow_const (Or.inl hne)).continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab
  have hg_int : IntervalIntegrable g volume a b :=
    intervalIntegrable_sub_rpow (by linarith)
  have hfg_int : IntervalIntegrable (fun x => f x * g x) volume a b := by
    have hf_cont' : ContinuousOn f (uIcc a b) := by rwa [Set.uIcc_of_le hab]
    exact hg_int.continuousOn_mul hf_cont'
  have h_eq : ∫ x in a..b, 1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α) =
      ∫ x in a..b, f x * g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact integrand_eq (by linarith [hx.1]) (by linarith [hx.2])
  rw [h_eq]
  have hf_eval : ∫ x in a..b, f x = (b ^ α - a ^ α) / α := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by linarith : -1 < α - 1))]
    have heq : α - 1 + 1 = α := by ring
    rw [heq]
  have hg_eval : ∫ x in a..b, g x =
      (((n : ℝ) - a) ^ (1 - α) - ((n : ℝ) - b) ^ (1 - α)) / (1 - α) :=
    integral_sub_rpow (by linarith)
  rw [← hf_eval, ← hg_eval]
  -- Let `c = ∫ x in a..b, f x`. Show `f b < c ≤ f a` so `∃ x₀ ∈ [a, b)` with `f x₀ = c`.
  let c : ℝ := ∫ x in a..b, f x
  have hf_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp [f]
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt hx),
      Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy))]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx (1 - α))
      (Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith))
  have hf_strict_anti : ∀ {x y : ℝ}, 0 < x → x < y → f y < f x := by
    intro x y hx hxy
    dsimp [f]
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt hx),
      Real.rpow_neg (le_of_lt (lt_trans hx hxy))]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx (1 - α))
      (Real.rpow_lt_rpow (le_of_lt hx) hxy (by linarith))
  have hc_le : c ≤ f a := by
    have h1 : ∫ x in a..b, f x ≤ ∫ _ in a..b, f a :=
      intervalIntegral.integral_mono_on hab hf_int intervalIntegrable_const fun x hx =>
        hf_anti ha_pos hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, one_mul] at h1
    exact h1
  have hc_gt : f b < c := by
    let m : ℝ := a + 1 / 2
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m, a, b]; linarith
    have hf_am : IntervalIntegrable f volume a m :=
      (hf_cont.mono (Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham
    have hf_mb : IntervalIntegrable f volume m b :=
      (hf_cont.mono (Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb
    have hsplit : c = (∫ x in a..m, f x) + (∫ x in m..b, f x) :=
      (intervalIntegral.integral_add_adjacent_intervals hf_am hf_mb).symm
    have h1 : (1 / 2 : ℝ) * f m ≤ ∫ x in a..m, f x := by
      have hle := intervalIntegral.integral_mono_on ham intervalIntegrable_const hf_am fun x hx =>
        hf_anti (by linarith [hx.1]) hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : m - a = 1 / 2 := by dsimp [m]; ring
      rwa [this] at hle
    have h2 : (1 / 2 : ℝ) * f b ≤ ∫ x in m..b, f x := by
      have hle := intervalIntegral.integral_mono_on hmb intervalIntegrable_const hf_mb fun x hx =>
        hf_anti (by linarith [hx.1]) hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : b - m = 1 / 2 := by dsimp [m, a, b]; ring
      rwa [this] at hle
    have hfm_gt : f b < f m := hf_strict_anti (by dsimp [m]; linarith) (by dsimp [m, a, b]; linarith)
    linarith
  have hmem_Icc : c ∈ Icc (f b) (f a) := ⟨le_of_lt hc_gt, hc_le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hab hf_cont hmem_Icc
  have hx₀_lt_b : x₀ < b := by
    rcases lt_or_eq_of_le hx₀_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hnx₀_pos : 0 < (n : ℝ) - x₀ := by linarith
  -- Pointwise on `[a, b)`, `(f x - c) * (g x - g x₀) ≤ 0`, i.e., `f x * g x ≤ c * g x + g x₀ * f x - c * g x₀`.
  have hpt : ∀ x ∈ Ico a b, f x * g x ≤ c * g x + g x₀ * f x - c * g x₀ := by
    intro x hx
    have hnx_pos : 0 < (n : ℝ) - x := by linarith [hx.2]
    have hprod : (f x - c) * (g x - g x₀) ≤ 0 := by
      rcases le_total x x₀ with hle | hge
      · have h1 : 0 ≤ f x - c := by
          rw [← hx₀_eq]; linarith [hf_anti (by linarith [hx.1]) hle]
        have h2 : g x - g x₀ ≤ 0 := by
          dsimp [g]
          rw [Real.rpow_neg (le_of_lt hnx_pos), Real.rpow_neg (le_of_lt hnx₀_pos)]
          have hle' : ((n : ℝ) - x₀) ^ α ≤ ((n : ℝ) - x) ^ α :=
            Real.rpow_le_rpow (le_of_lt hnx₀_pos) (by linarith) (le_of_lt hα0)
          linarith [inv_anti₀ (Real.rpow_pos_of_pos hnx₀_pos α) hle']
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      · have h1 : f x - c ≤ 0 := by
          rw [← hx₀_eq]; linarith [hf_anti (by linarith [hx₀_mem.1]) hge]
        have h2 : 0 ≤ g x - g x₀ := by
          dsimp [g]
          rw [Real.rpow_neg (le_of_lt hnx_pos), Real.rpow_neg (le_of_lt hnx₀_pos)]
          have hle' : ((n : ℝ) - x) ^ α ≤ ((n : ℝ) - x₀) ^ α :=
            Real.rpow_le_rpow (le_of_lt hnx_pos) (by linarith) (le_of_lt hα0)
          linarith [inv_anti₀ (Real.rpow_pos_of_pos hnx_pos α) hle']
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  have hrhs_int : IntervalIntegrable (fun x => c * g x + g x₀ * f x - c * g x₀) volume a b :=
    ((hg_int.const_mul c).add (hf_int.const_mul (g x₀))).sub intervalIntegrable_const
  have hae : ∀ᵐ x ∂volume.restrict (Icc a b), f x * g x ≤ c * g x + g x₀ * f x - c * g x₀ := by
    have hne : ∀ᵐ x ∂volume.restrict (Icc a b), x ≠ b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hzero : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx _
      exact hx
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with x hx hxb
    exact hpt x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hfg_int hrhs_int hae
  have h_eval_rhs : ∫ x in a..b, (c * g x + g x₀ * f x - c * g x₀) = c * ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_sub ((hg_int.const_mul c).add (hf_int.const_mul (g x₀)))
        intervalIntegrable_const,
      intervalIntegral.integral_add (hg_int.const_mul c) (hf_int.const_mul (g x₀)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hba, one_mul]
    change c * (∫ x in a..b, g x) + g x₀ * c - c * g x₀ = c * (∫ x in a..b, g x)
    ring
  linarith

private lemma discrete_term_le {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α *
        ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) ≤
      ((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) * ((j : ℝ) - 1) ^ (-α) -
        ((n : ℝ) - (j : ℝ)) ^ (1 - α) * (j : ℝ) ^ (-α) := by
  have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hj2 hjn)
  have hjnr : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1ma_pos : 0 < 1 - α := by linarith
  have hnj_nn : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by linarith
  have hnj1_pos : (0 : ℝ) < (n : ℝ) - ((j : ℝ) - 1) := by linarith
  let A : ℝ := ((j : ℝ) - 1) ^ (-α)
  let B : ℝ := (j : ℝ) ^ (-α)
  let P : ℝ := ((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α)
  let Q : ℝ := ((n : ℝ) - (j : ℝ)) ^ (1 - α)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hj1_pos (-α)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hj_pos (-α)
  have hAB_pos : 0 < A - B := by
    dsimp [A, B]
    rw [Real.rpow_neg (le_of_lt hj1_pos), Real.rpow_neg (le_of_lt hj_pos)]
    have hlt : ((j : ℝ) - 1) ^ α < (j : ℝ) ^ α :=
      Real.rpow_lt_rpow (le_of_lt hj1_pos) (by linarith) hα0
    linarith [inv_strictAnti₀ (Real.rpow_pos_of_pos hj1_pos α) hlt]
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hnj1_pos (1 - α)
  have hPQ_pos : 0 < P - Q := by
    dsimp [P, Q]
    have hlt : ((n : ℝ) - (j : ℝ)) ^ (1 - α) < ((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) :=
      Real.rpow_lt_rpow hnj_nn (by linarith) h1ma_pos
    linarith
  -- Step 1: `((j : ℝ) - α) * (A - B) ≤ (1 - α) * A`
  have hstep1 : ((j : ℝ) - α) * (A - B) ≤ (1 - α) * A := by
    have hratio : A / B ≤ 1 + α / ((j : ℝ) - 1) := by
      have hAB_eq : A / B = (1 + 1 / ((j : ℝ) - 1)) ^ α := by
        dsimp [A, B]
        rw [Real.rpow_neg (le_of_lt hj1_pos), Real.rpow_neg (le_of_lt hj_pos),
          inv_div_inv, ← Real.div_rpow (le_of_lt hj_pos) (le_of_lt hj1_pos)]
        congr 1; field_simp [ne_of_gt hj1_pos]; ring
      rw [hAB_eq]
      have hb := bernoulli_rpow_le (div_nonneg zero_le_one (le_of_lt hj1_pos))
        (le_of_lt hα0) (by linarith)
      have hmul : α * (1 / ((j : ℝ) - 1)) = α / ((j : ℝ) - 1) := by ring
      linarith
    have hAB_le : (A - B) * ((j : ℝ) - 1) ≤ α * B := by
      have h1 : A ≤ (1 + α / ((j : ℝ) - 1)) * B := (div_le_iff₀ hB_pos).mp hratio
      have h2 : A - B ≤ (α / ((j : ℝ) - 1)) * B := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hj1_pos)
      have hr : (α / ((j : ℝ) - 1)) * B * ((j : ℝ) - 1) = α * B := by
        field_simp [ne_of_gt hj1_pos]
      linarith
    have hB_ge : ((j : ℝ) - 1) * (A - B) ≤ (1 - α) * B := by
      have h1 : α * B ≤ (1 - α) * B := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
      linarith
    have hA_eq : (1 - α) * A = (1 - α) * (A - B) + (1 - α) * B := by ring
    linarith
  -- Step 2: `((n : ℝ) - (j : ℝ)) * (P - Q) ≤ (1 - α) * Q`
  have hstep2 : ((n : ℝ) - (j : ℝ)) * (P - Q) ≤ (1 - α) * Q := by
    by_cases hjeq : j = n
    · subst hjeq
      have hQ0 : Q = 0 := by
        dsimp [Q]; rw [sub_self, Real.zero_rpow (ne_of_gt h1ma_pos)]
      simp [hQ0]
    · have hlt_nat : j < n := lt_of_le_of_ne hjn hjeq
      have hlt_real : (j : ℝ) < (n : ℝ) := by exact_mod_cast hlt_nat
      have hnj_pos : 0 < (n : ℝ) - (j : ℝ) := by linarith
      have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hnj_pos (1 - α)
      have hratio : P / Q ≤ 1 + (1 - α) / ((n : ℝ) - (j : ℝ)) := by
        have hPQ_eq : P / Q = (1 + 1 / ((n : ℝ) - (j : ℝ))) ^ (1 - α) := by
          dsimp [P, Q]
          rw [← Real.div_rpow (le_of_lt hnj1_pos) (le_of_lt hnj_pos)]
          congr 1; field_simp [ne_of_gt hnj_pos]; ring
        rw [hPQ_eq]
        have hb := bernoulli_rpow_le (div_nonneg zero_le_one (le_of_lt hnj_pos))
          (le_of_lt h1ma_pos) (by linarith)
        have hmul : (1 - α) * (1 / ((n : ℝ) - (j : ℝ))) = (1 - α) / ((n : ℝ) - (j : ℝ)) := by ring
        linarith
      have h1 : P ≤ (1 + (1 - α) / ((n : ℝ) - (j : ℝ))) * Q := (div_le_iff₀ hQ_pos).mp hratio
      have h2 : P - Q ≤ ((1 - α) / ((n : ℝ) - (j : ℝ))) * Q := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hnj_pos)
      have hr : ((1 - α) / ((n : ℝ) - (j : ℝ))) * Q * ((n : ℝ) - (j : ℝ)) = (1 - α) * Q := by
        field_simp [ne_of_gt hnj_pos]
      linarith
  -- Step 3: weighted AM-GM: `(n - 1)^(1 - α) * n^α ≤ (1 - α)(n - 1) + α * n = n - 1 + α ≤ n - α`
  have hstep3 : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α ≤ (n : ℝ) - α := by
    have ham := Real.geom_mean_le_arith_mean2_weighted (le_of_lt h1ma_pos) (le_of_lt hα0)
      (le_of_lt hn1_pos) (le_of_lt hn_pos) (by ring)
    linarith
  -- Combine Steps 1, 2, 3:
  have hcomb1 : ((j : ℝ) - α) * (A - B) * (P - Q) ≤ (1 - α) * A * (P - Q) :=
    mul_le_mul_of_nonneg_right hstep1 (le_of_lt hPQ_pos)
  have hcomb2 : ((n : ℝ) - (j : ℝ)) * (P - Q) * (A - B) ≤ (1 - α) * Q * (A - B) :=
    mul_le_mul_of_nonneg_right hstep2 (le_of_lt hAB_pos)
  have hsum : ((n : ℝ) - α) * ((A - B) * (P - Q)) ≤ (1 - α) * (P * A - Q * B) := by
    linarith
  have hfinal : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * ((A - B) * (P - Q)) ≤
      (1 - α) * (P * A - Q * B) :=
    le_trans (mul_le_mul_of_nonneg_right hstep3 (mul_nonneg (le_of_lt hAB_pos) (le_of_lt hPQ_pos)))
      hsum
  have hdiv := (div_le_iff₀ h1ma_pos).mpr (by linarith : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α *
    ((A - B) * (P - Q)) ≤ (P * A - Q * B) * (1 - α))
  change ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * ((A - B) * ((P - Q) / (1 - α))) ≤ P * A - Q * B
  have hlhs_eq : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * ((A - B) * ((P - Q) / (1 - α))) =
      ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * ((A - B) * (P - Q)) / (1 - α) := by ring
  rw [hlhs_eq]
  exact hdiv

private lemma sum_telescoping (f : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (f (j - 1) - f j) = f 1 - f n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem main_proof :
    ∀ (n : ℕ), 2 ≤ n → ∀ (α : ℝ), 0 < α → α ≤ 1 / 2 →
    ∑ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) := by
  intro n hn α hα0 hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hc_pos : 0 < ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α :=
    mul_pos (Real.rpow_pos_of_pos hn1_pos (1 - α)) (Real.rpow_pos_of_pos hn_pos α)
  -- Step 1: Bound each integral by Chebyshev, rewriting factor into `((j-1)^(-α) - j^(-α)) / α`
  have h1 : ∑ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      (1 / α) * ∑ j ∈ Finset.Icc 2 n,
        (((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hcoeff_nn : 0 ≤ 1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α)) := by positivity
    have hcheb := mul_le_mul_of_nonneg_left (chebyshev_step hj.1 hj.2 hα0 hα1) hcoeff_nn
    have hrew : (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ((((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) =
        (1 / α) * ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) := by
      rw [Real.rpow_neg (le_of_lt hj1_pos), Real.rpow_neg (le_of_lt hj_pos)]
      have hp1 : (0 : ℝ) < ((j : ℝ) - 1) ^ α := Real.rpow_pos_of_pos hj1_pos α
      have hp2 : (0 : ℝ) < (j : ℝ) ^ α := Real.rpow_pos_of_pos hj_pos α
      field_simp [ne_of_gt hα0, ne_of_gt hp1, ne_of_gt hp2]
    linarith
  -- Step 2: Telescope the discrete sum to `≤ 1 / n^α`
  have h2 : ∑ j ∈ Finset.Icc 2 n,
        (((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) ≤
      1 / (n : ℝ) ^ α := by
    let F : ℕ → ℝ := fun k => ((n : ℝ) - (k : ℝ)) ^ (1 - α) * (k : ℝ) ^ (-α)
    have hsum_le : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α *
        ∑ j ∈ Finset.Icc 2 n,
          (((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
            ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) ≤
        ∑ j ∈ Finset.Icc 2 n, (F (j - 1) - F j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      simpa [F, hcast] using discrete_term_le hj.1 hj.2 hα0 hα1
    rw [sum_telescoping F n hn] at hsum_le
    have hF1 : F 1 = ((n : ℝ) - 1) ^ (1 - α) := by
      simp [F, Real.one_rpow]
    have hFn : F n = 0 := by
      simp [F, sub_self, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
    rw [hF1, hFn, sub_zero] at hsum_le
    have hbound : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α *
        (∑ j ∈ Finset.Icc 2 n,
          (((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
            ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) ≤
        ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * (1 / (n : ℝ) ^ α) := by
      have hsimp : ((n : ℝ) - 1) ^ (1 - α) * (n : ℝ) ^ α * (1 / (n : ℝ) ^ α) =
          ((n : ℝ) - 1) ^ (1 - α) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos α)]
      linarith
    exact le_of_mul_le_mul_left hbound hc_pos
  -- Step 3: Combine with `1 / (α * n^α) ≤ RHS`
  have h3 : (1 / α) * (1 / (n : ℝ) ^ α) = 1 / (α * (n : ℝ) ^ α) := by ring
  have h4 := rhs_lower_bound hn hα0 hα1
  have h12 : (1 / α) * ∑ j ∈ Finset.Icc 2 n,
        (((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) ≤
      1 / (α * (n : ℝ) ^ α) := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end OMA.P_mo_230175

theorem OMA.solution : type_of% @OMA.S_mo_230175.main := OMA.P_mo_230175.main_proof
