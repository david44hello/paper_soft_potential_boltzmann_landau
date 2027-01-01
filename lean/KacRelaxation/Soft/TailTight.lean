-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ}

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma large_sqrt_bound {x : ℝ} (hx : 4 ≤ x) :
    x ≤ 4 * (√x - 1)^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hs : 2 ≤ √x := by
    simpa only [sqrt_four_eq_two] using Real.sqrt_le_sqrt hx
  nlinarith [Real.sq_sqrt hx0, sq_nonneg (√x - 2)]

private lemma small_sqrt_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 4) :
    (x - 1)^2 ≤ 9 * (√x - 1)^2 := by
  have hs : √x ≤ 2 := by
    simpa only [sqrt_four_eq_two] using Real.sqrt_le_sqrt h
  have hs' : (√x + 1)^2 ≤ 9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ √x + 4 by positivity)]
  have heq : (√x + 1) * (√x - 1) = x - 1 := by
    nlinarith [Real.sq_sqrt hx]
  calc
    (x - 1)^2 = (√x + 1)^2 * (√x - 1)^2 := by
      rw [← mul_pow, heq]
    _ ≤ 9 * (√x - 1)^2 :=
      mul_le_mul_of_nonneg_right hs' (sq_nonneg _)

private lemma tight_pointwise {x : ℝ} (hx : 0 ≤ x) :
    x * log x - x + 1 ≤
      12 * (√x - 1)^2 + x * max 0 (log x - log 4) := by
  rcases le_total x 4 with h | h
  · have hlog : x * log x - x + 1 ≤ (x - 1)^2 := by
      rcases hx.eq_or_lt with hz | hp
      · rw [← hz]
        norm_num
      · nlinarith [mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos hp) hx]
    have htail : 0 ≤ x * max 0 (log x - log 4) :=
      mul_nonneg hx (le_max_left _ _)
    nlinarith [small_sqrt_bound hx h, sq_nonneg (√x - 1)]
  · have htail := mul_le_mul_of_nonneg_left
      (le_max_right (0 : ℝ) (log x - log 4)) hx
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)) hx
    nlinarith [large_sqrt_bound h]

/-- Estimated using x ≤ 4(sqrt x-1)^2 for x ≥ 4, and
x log x - x + 1 ≤ (x-1)^2 on the remaining interval. -/
theorem tight_integral (hf : Density μ F) (hi : FiniteH μ F)
    (hr : Integrable (fun x => (√(F x) - 1)^2) μ)
    (ht : Integrable (fun x => F x * max 0 (log (F x) - log 4)) μ) :
    H μ F ≤ 12 * (∫ x, (√(F x) - 1)^2 ∂μ) +
      ∫ x, F x * max 0 (log (F x) - log 4) ∂μ := by
  have hF : Integrable F μ := density_integrable hf
  have hlog : Integrable (fun x => F x * log (F x)) μ := hi
  have hsub : Integrable (fun x => F x * log (F x) - F x) μ :=
    hlog.sub hF
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hmul : Integrable (fun x => 12 * (√(F x) - 1)^2) μ :=
    hr.const_mul 12
  have hone : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
    simp [Measure.real]
  have hle :
      (∫ x, F x * log (F x) - F x + 1 ∂μ) ≤
        ∫ x, 12 * (√(F x) - 1)^2 +
          F x * max 0 (log (F x) - log 4) ∂μ := by
    refine integral_mono_ae (hsub.add h1) (hmul.add ht) ?_
    filter_upwards [hf.nonneg] with x hx
    exact tight_pointwise hx
  rw [integral_add hsub h1, integral_sub hlog hF, hf.mass, hone,
    sub_add_cancel, integral_add hmul ht, integral_const_mul] at hle
  exact hle

theorem tail_sqrt (hf : Density μ F) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ x in {x | exp (s+log 4) < F x}, ENNReal.ofReal (F x) ∂μ) ≤
    4 * ∫⁻ x in {x | exp s < F x}, ENNReal.ofReal ((√(F x) - 1)^2) ∂μ := by
  have h4 : (4 : ℝ) ≤ exp (s + log 4) := by
    calc
      (4 : ℝ) = exp (log 4) :=
        (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm
      _ ≤ exp (s + log 4) := Real.exp_le_exp.mpr (by linarith)
  have hexp : exp s ≤ exp (s + log 4) := by
    exact Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)))
  have hsub : {x | exp (s + log 4) < F x} ⊆ {x | exp s < F x} := by
    intro x hx
    exact lt_of_le_of_lt hexp hx
  have hm : MeasurableSet {x | exp (s + log 4) < F x} :=
    measurableSet_lt measurable_const hf.meas
  calc
    (∫⁻ x in {x | exp (s + log 4) < F x}, ENNReal.ofReal (F x) ∂μ) ≤
        ∫⁻ x in {x | exp (s + log 4) < F x},
          (4 : ℝ≥0∞) * ENNReal.ofReal ((√(F x) - 1)^2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hm] with x hx
      change exp (s + log 4) < F x at hx
      calc
        ENNReal.ofReal (F x) ≤
            ENNReal.ofReal (4 * (√(F x) - 1)^2) :=
          ENNReal.ofReal_le_ofReal (large_sqrt_bound (h4.trans hx.le))
        _ = (4 : ℝ≥0∞) * ENNReal.ofReal ((√(F x) - 1)^2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
    _ = 4 * ∫⁻ x in {x | exp (s + log 4) < F x},
          ENNReal.ofReal ((√(F x) - 1)^2) ∂μ := by
      apply lintegral_const_mul'
      norm_num
    _ ≤ 4 * ∫⁻ x in {x | exp s < F x},
          ENNReal.ofReal ((√(F x) - 1)^2) ∂μ :=
      mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) (by norm_num)

end KacRelaxation.Soft
