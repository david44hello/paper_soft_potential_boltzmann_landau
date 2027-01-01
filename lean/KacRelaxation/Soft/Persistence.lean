-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem laplace_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (fun x => x) μ)
    {a t : ℝ} (ha : (∫ x, x ∂μ) ≤ a) (ht : 0 ≤ t) :
    exp (-a * t) ≤ ∫ x, exp (-x * t) ∂μ := by
  have hexp : Integrable (fun x : ℝ => exp (-x * t)) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ => exp (-x * t)) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [hμ] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht)
  have hdiff : Integrable (fun x : ℝ => a - x) μ :=
    (integrable_const a).sub hi
  have hscale : Integrable (fun x : ℝ => t * (a - x)) μ :=
    hdiff.const_mul t
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
    integrable_const 1
  have hlin : Integrable (fun x : ℝ => t * (a - x) + 1) μ :=
    hscale.add hone
  calc
    exp (-a * t) ≤ exp (-a * t) * (t * (a - (∫ x, x ∂μ)) + 1) := by
      apply le_mul_of_one_le_right (Real.exp_pos _).le
      exact le_add_of_nonneg_left (mul_nonneg ht (sub_nonneg.mpr ha))
    _ = ∫ x, exp (-a * t) * (t * (a - x) + 1) ∂μ := by
      rw [integral_const_mul, integral_add hscale hone, integral_const_mul,
        integral_sub (integrable_const a) hi]
      simp [integral_const, Measure.real]
    _ ≤ ∫ x, exp (-x * t) ∂μ := by
      refine integral_mono_ae (hlin.const_mul (exp (-a * t))) hexp ?_
      filter_upwards with x
      calc
        exp (-a * t) * (t * (a - x) + 1) ≤
            exp (-a * t) * exp (t * (a - x)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = exp (-x * t) := by
          rw [← Real.exp_add]
          congr 1
          ring

theorem persistence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {u v f : Ω → ℝ}
    (hu : Integrable (fun x => (u x)^2) μ) (hunit : (∫ x, (u x)^2 ∂μ) = 1)
    (hs : ∀ x, x ∉ A → u x = 0) (hf : Integrable f μ)
    (hv : ∀ᵐ x ∂μ, (v x)^2 ≤ 2 * f x) {c : ℝ}
    (hc : 0 < c) (hle : c ≤ ∫ x, u x * v x ∂μ) :
    1/2 * c^2 ≤ ∫ x in A, f x ∂μ := by
  have huv : Integrable (fun x => u x * v x) μ := by
    by_contra h
    rw [integral_undef h] at hle
    exact (not_le_of_gt hc) hle
  have hu' : Integrable (fun x => c^2 * (u x)^2) μ :=
    hu.const_mul (c^2)
  have hf' : Integrable (fun x => 2 * A.indicator f x) μ :=
    (hf.indicator hA).const_mul 2
  have hbound :
      (∫ x, 2 * c * (u x * v x) ∂μ) ≤
        ∫ x, c^2 * (u x)^2 + 2 * A.indicator f x ∂μ := by
    refine integral_mono_ae (huv.const_mul (2 * c)) (hu'.add hf') ?_
    filter_upwards [hv] with x hx
    change 2 * c * (u x * v x) ≤ c^2 * (u x)^2 + 2 * A.indicator f x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      nlinarith only [sq_nonneg (c * u x - v x), hx]
    · simp [Set.indicator, h, hs x h]
  rw [integral_const_mul, integral_add hu' hf', integral_const_mul,
    hunit, integral_const_mul, integral_indicator hA] at hbound
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * c by positivity)
  linarith only [hbound, hmul]

end KacRelaxation.Soft
