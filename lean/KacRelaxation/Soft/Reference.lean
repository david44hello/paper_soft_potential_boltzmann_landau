-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

/-- Jacobian cost allowing three quarters of the available radial budget. -/
theorem wide_reference_bound {N m E : ℝ} (hm : 1 ≤ m) (hN : 8 * m ≤ N)
    (he : 8 * m ≤ E) (hg : E ≤ 3 * N / 4) :
    -(log (Real.Gamma (N / 2)) - log (Real.Gamma ((N-m) / 2)) -
      (m / 2) * log (π * N) + ((N-m-2) / 2) * log (1 - E / N)) ≤ 2 * E := by
  set a : ℝ := (N - m) / 2
  set x : ℝ := E / N
  set t₁ : ℝ := m / (m + 2)
  set t₂ : ℝ := 2 / (m + 2)
  have hN_pos : 0 < N := by linarith
  have hE_pos : 0 < E := by linarith
  have ha1_lb : 5 * N / 16 ≤ a - 1 := by
    dsimp only [a]
    linarith
  have ha1_pos : 0 < a - 1 := by linarith
  have hN2_pos : 0 < N / 2 := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  have hm2_ne : m + 2 ≠ 0 := ne_of_gt hm2_pos
  have ht1_nonneg : 0 ≤ t₁ := div_nonneg (by linarith) (by linarith)
  have ht2_nonneg : 0 ≤ t₂ := div_nonneg (by linarith) (by linarith)
  have ht_sum : t₁ + t₂ = 1 := by
    dsimp only [t₁, t₂]
    rw [← add_div, div_self hm2_ne]
  have ha_comb : t₁ * (a - 1) + t₂ * (N / 2) = a := by
    dsimp only [a, t₁, t₂]
    calc m / (m + 2) * ((N - m) / 2 - 1) + 2 / (m + 2) * (N / 2)
        = (m * (m + 2)⁻¹) * ((N - m) / 2 - 1) + (2 * (m + 2)⁻¹) * (N / 2) := by
            rw [div_eq_mul_inv m (m + 2), div_eq_mul_inv 2 (m + 2)]
      _ = ((m + 2) * (m + 2)⁻¹) * ((N - m) / 2) := by ring
      _ = (N - m) / 2 := by rw [mul_inv_cancel₀ hm2_ne, one_mul]
  have h_conv : log (Real.Gamma a) ≤
      t₁ * log (Real.Gamma (a - 1)) + t₂ * log (Real.Gamma (N / 2)) := by
    have h := convexOn_log_Gamma.2 (mem_Ioi.mpr ha1_pos) (mem_Ioi.mpr hN2_pos)
      ht1_nonneg ht2_nonneg ht_sum
    have h' : log (Real.Gamma (t₁ * (a - 1) + t₂ * (N / 2))) ≤
        t₁ * log (Real.Gamma (a - 1)) + t₂ * log (Real.Gamma (N / 2)) := by
      simpa only [Function.comp_apply, smul_eq_mul] using h
    rwa [ha_comb] at h'
  have h_conv_mul : (m + 2) * log (Real.Gamma a) ≤
      m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma (N / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left h_conv (le_of_lt hm2_pos)
    have h2 : (m + 2) * (t₁ * log (Real.Gamma (a - 1)) + t₂ * log (Real.Gamma (N / 2))) =
        m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma (N / 2)) := by
      dsimp only [t₁, t₂]
      calc (m + 2) * (m / (m + 2) * log (Real.Gamma (a - 1)) +
              2 / (m + 2) * log (Real.Gamma (N / 2)))
          = (m + 2) * ((m * (m + 2)⁻¹) * log (Real.Gamma (a - 1)) +
              (2 * (m + 2)⁻¹) * log (Real.Gamma (N / 2))) := by
              rw [div_eq_mul_inv m (m + 2), div_eq_mul_inv 2 (m + 2)]
        _ = ((m + 2) * (m + 2)⁻¹) *
              (m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma (N / 2))) := by ring
        _ = m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma (N / 2)) := by
              rw [mul_inv_cancel₀ hm2_ne, one_mul]
    linarith
  have h_gamma_eq : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    have h1 : Real.Gamma (a - 1 + 1) = (a - 1) * Real.Gamma (a - 1) :=
      Real.Gamma_add_one (ne_of_gt ha1_pos)
    rw [sub_add_cancel] at h1
    exact h1
  have h_log_gamma : log (Real.Gamma a) = log (a - 1) + log (Real.Gamma (a - 1)) := by
    rw [h_gamma_eq, Real.log_mul (ne_of_gt ha1_pos) (ne_of_gt (Real.Gamma_pos_of_pos ha1_pos))]
  have h_gamma_diff : (m / 2) * log (a - 1) ≤ log (Real.Gamma (N / 2)) - log (Real.Gamma a) := by
    have h_expand : (m + 2) * log (Real.Gamma a) =
        m * log (a - 1) + m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma a) := by
      calc (m + 2) * log (Real.Gamma a)
          = m * log (Real.Gamma a) + 2 * log (Real.Gamma a) := by ring
        _ = m * (log (a - 1) + log (Real.Gamma (a - 1))) + 2 * log (Real.Gamma a) := by
              rw [h_log_gamma]
        _ = m * log (a - 1) + m * log (Real.Gamma (a - 1)) + 2 * log (Real.Gamma a) := by ring
    have h_half : (m / 2) * log (a - 1) = (m * log (a - 1)) / 2 := by ring
    linarith
  have hpiN_pos : 0 < π * N := mul_pos Real.pi_pos hN_pos
  have h_ratio_pos : 0 < (π * N) / (a - 1) := div_pos hpiN_pos ha1_pos
  have h_ratio_le : (π * N) / (a - 1) ≤ 13 := by
    rw [div_le_iff₀ ha1_pos]
    have hpiN_le : π * N ≤ 4 * N :=
      mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (le_of_lt hN_pos)
    linarith
  have h_log_ratio : log (π * N) - log (a - 1) ≤ 12 := by
    rw [← Real.log_div (ne_of_gt hpiN_pos) (ne_of_gt ha1_pos)]
    have h1 := Real.log_le_sub_one_of_pos h_ratio_pos
    linarith
  have h_part1 : (m / 2) * log (π * N) - (log (Real.Gamma (N / 2)) - log (Real.Gamma a)) ≤ E := by
    have h1 : (m / 2) * (log (π * N) - log (a - 1)) ≤ (m / 2) * 12 :=
      mul_le_mul_of_nonneg_left h_log_ratio (by linarith)
    have h2 : (m / 2) * (log (π * N) - log (a - 1)) =
        (m / 2) * log (π * N) - (m / 2) * log (a - 1) := by ring
    linarith
  have hx_nonneg : 0 ≤ x := div_nonneg (le_of_lt hE_pos) (le_of_lt hN_pos)
  have hx_le : x ≤ 3 / 4 := by
    dsimp only [x]
    rw [div_le_iff₀ hN_pos]
    linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have h_neg_log : -log (1 - x) ≤ 2 * x := by
    have hlog : -(3/2 : ℝ) ≤ log (1/4) := by
      rw [one_div,Real.log_inv,show (4:ℝ) = 2*2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have hchord := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1:ℝ) ∈ Ioi 0 by simp) (show (1/4:ℝ) ∈ Ioi 0 by norm_num)
      (show 0 ≤ 1-4*x/3 by linarith) (show 0 ≤ 4*x/3 by positivity)
      (show 1-4*x/3+4*x/3 = 1 by ring)
    simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at hchord
    rw [show (1-4*x/3)*1 + 4*x/3*(1/4) = 1-x by ring] at hchord
    linarith only [hchord, mul_le_mul_of_nonneg_left hlog hx_nonneg]
  have h_part2 : -(((N - m - 2) / 2) * log (1 - x)) ≤ E := by
    have h_coef_nonneg : 0 ≤ (N - m - 2) / 2 := by linarith
    have h_coef_le : (N - m - 2) / 2 ≤ N / 2 := by linarith
    have h1 : ((N - m - 2) / 2) * (-log (1 - x)) ≤ ((N - m - 2) / 2) * (2 * x) :=
      mul_le_mul_of_nonneg_left h_neg_log h_coef_nonneg
    have h2 : ((N - m - 2) / 2) * (2 * x) ≤ (N / 2) * (2 * x) :=
      mul_le_mul_of_nonneg_right h_coef_le (by linarith)
    have h3 : (N / 2) * (2 * x) = E := by
      dsimp only [x]
      calc (N / 2) * (2 * (E / N))
          = (N * N⁻¹) * E := by rw [div_eq_mul_inv E N]; ring
        _ = E := by rw [mul_inv_cancel₀ (ne_of_gt hN_pos), one_mul]
    have h4 : -(((N - m - 2) / 2) * log (1 - x)) = ((N - m - 2) / 2) * (-log (1 - x)) := by ring
    linarith
  linarith

end KacRelaxation.Sphere
