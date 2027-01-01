-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma entropy_lower_bound {x : ℝ} (hx : 0 ≤ x) :
    x - 1 ≤ x * log x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx
    rw [mul_neg, mul_sub, mul_inv_cancel₀ h.ne', mul_one] at hmul
    linarith

theorem density_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hf : Density μ F) : Integrable F μ := by
  by_contra h
  have hm := hf.mass
  rw [integral_undef h] at hm
  exact zero_ne_one hm

theorem H_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hf : Density μ F) : 0 ≤ H μ F := by
  unfold H
  by_cases hi : Integrable (fun x => F x * log (F x)) μ
  · have hiF := density_integrable hf
    have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    calc
      (0 : ℝ) = ∫ x, F x - 1 ∂μ := by
        rw [integral_sub hiF hi1, hf.mass]
        simp [integral_const]
      _ ≤ ∫ x, F x * log (F x) ∂μ := by
        apply integral_mono_ae (hiF.sub hi1) hi
        filter_upwards [hf.nonneg] with x hx
        exact entropy_lower_bound hx
  · exact le_of_eq (integral_undef hi).symm

theorem finite_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hf : Density μ F) (hb : Bdd μ F) : FiniteH μ F := by
  obtain ⟨B, hB⟩ := hb
  unfold FiniteH
  have hi : Integrable (fun _ : Ω => B ^ 2 + 1) μ := integrable_const _
  refine hi.mono' ?_ ?_
  · exact (hf.meas.mul (Real.measurable_log.comp hf.meas)).aestronglyMeasurable
  · filter_upwards [hf.nonneg, hB] with x hx hBx
    change ‖F x * log (F x)‖ ≤ B ^ 2 + 1
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [entropy_lower_bound hx, sq_nonneg B]
    · rcases hx.eq_or_lt with h | h
      · rw [← h, zero_mul]
        positivity
      · have hlog : log (F x) ≤ B :=
          (Real.log_le_sub_one_of_pos h).trans (by linarith)
        calc
          F x * log (F x) ≤ F x * B := mul_le_mul_of_nonneg_left hlog hx
          _ ≤ B * B := mul_le_mul_of_nonneg_right hBx (hx.trans hBx)
          _ ≤ B ^ 2 + 1 := by nlinarith

theorem entropy_cap {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure (Idx n → X)} [IsProbabilityMeasure μ] {F : (Idx n → X) → ℝ} {K : ℝ}
    (hf : Density μ F) (hc : Capped μ F K) : h μ F ≤ K := by
  unfold Capped at hc
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hfin := finite_of_bdd hf ⟨exp (K * Count n), hc⟩
  unfold FiniteH at hfin
  have hmul := (density_integrable hf).const_mul (K * Count n)
  unfold h H
  apply (div_le_iff₀ hN).2
  calc
    (∫ v, F v * log (F v) ∂μ) ≤ ∫ v, (K * Count n) * F v ∂μ := by
      apply integral_mono_ae hfin hmul
      filter_upwards [hf.nonneg, hc] with v hv hv'
      change F v * log (F v) ≤ K * Count n * F v
      rcases hv.eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hl := Real.log_le_log hpos hv'
        rw [Real.log_exp] at hl
        rw [mul_comm (K * Count n)]
        exact mul_le_mul_of_nonneg_left hl hv
    _ = K * Count n := by
      rw [integral_const_mul, hf.mass, mul_one]

end KacRelaxation
