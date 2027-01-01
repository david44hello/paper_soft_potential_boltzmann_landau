-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma moment_rpow_lower {x k : ℝ} (hx : 0 ≤ x) (hk : 1 < k) :
    1 + k * (x - 1) ≤ x ^ k := by
  rcases hx.eq_or_lt with h | h
  · subst x
    have hp : 0 ≤ (0 : ℝ) ^ k := Real.rpow_nonneg le_rfl _
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-Real.log x)) h.le
    rw [Real.exp_neg, Real.exp_log h, mul_inv_cancel₀ h.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (Real.log x * (k - 1))) h.le
    have hxk : x * Real.exp (Real.log x * (k - 1)) = x ^ k := by
      rw [Real.rpow_def_of_pos h,
        show Real.log x * k = Real.log x + Real.log x * (k - 1) by ring,
        Real.exp_add, Real.exp_log h]
    rw [hxk] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hk.le)
    linear_combination h₂ + h₃

private lemma moment_sum_lower {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    (v : Idx n → X) {E k : ℝ} (hv : energy v = E)
    (hE : Count n ≤ E) (hk : 1 < k) :
    Count n ≤ ∑ i : Idx n, ‖v i‖ ^ (2 * k) := by
  have hk₀ : 0 ≤ k := by linarith
  have hone : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
    simp [Idx, Count]
  calc
    Count n ≤ Count n + k * (E - Count n) :=
      le_add_of_nonneg_right (mul_nonneg hk₀ (sub_nonneg.mpr hE))
    _ = ∑ i : Idx n, (1 + k * (‖v i‖ ^ 2 - 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hone]
      rw [show (∑ i : Idx n, ‖v i‖ ^ 2) = E from hv]
    _ ≤ ∑ i : Idx n, ‖v i‖ ^ (2 * k) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.rpow_mul (norm_nonneg (v i)), Real.rpow_two]
      exact moment_rpow_lower (sq_nonneg _) hk

theorem moment_lower {n : ℕ} {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure (Idx n → X)}
    {F : (Idx n → X) → ℝ} (hf : Density μ F) (hs : Symmetric μ F)
    (hperm : ∀ e : Equiv.Perm (Idx n), MeasurePreserving (fun v => v ∘ e) μ μ)
    {E : ℝ} (he : ∀ᵐ v ∂μ, energy v = E) (hE : Count n ≤ E) {k : ℝ} (hk : 1 < k) :
    1 ≤ moment μ F k := by
  have hk₀ : 0 ≤ k := by linarith
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hF : Integrable F μ := by
    by_contra h
    have hm := hf.mass
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  let f : Idx n → (Idx n → X) → ℝ :=
    fun i v => ‖v i‖ ^ (2 * k) * F v
  have hint (i : Idx n) : Integrable (f i) μ := by
    refine (hF.const_mul (E ^ k)).mono' ?_ ?_
    · have hm : Measurable (fun v : Idx n → X => ‖v i‖ ^ (2 * k)) := by
        fun_prop
      exact (hm.mul hf.meas).aestronglyMeasurable
    · filter_upwards [he, hf.nonneg] with v hv hfv
      have hi : ‖v i‖ ^ 2 ≤ E := by
        rw [← hv]
        unfold energy
        exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change ‖‖v i‖ ^ (2 * k) * F v‖ ≤ E ^ k * F v
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg (v i)) (2 * k)) hfv),
        Real.rpow_mul (norm_nonneg (v i)), Real.rpow_two]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sq_nonneg _) hi hk₀) hfv
  have hcoord (i : Idx n) : (∫ v, f i v ∂μ) = moment μ F k := by
    let e : Equiv.Perm (Idx n) := Equiv.swap (0 : Idx n) i
    have hT := hperm e
    calc
      (∫ v, f i v ∂μ) = ∫ v, f 0 (v ∘ e) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs e] with v hv
        change ‖v i‖ ^ (2 * k) * F v =
          ‖v (e 0)‖ ^ (2 * k) * F (v ∘ e)
        rw [hv, show e 0 = i from Equiv.swap_apply_left _ _]
      _ = ∫ v, f 0 v ∂(μ.map (fun v => v ∘ e)) := by
        have hm : AEStronglyMeasurable (f 0) (μ.map (fun v => v ∘ e)) := by
          rw [hT.map_eq]
          exact (hint 0).aestronglyMeasurable
        exact (integral_map hT.measurable.aemeasurable hm).symm
      _ = ∫ v, f 0 v ∂μ := by rw [hT.map_eq]
      _ = moment μ F k := rfl
  have hsum : Integrable (fun v => ∑ i : Idx n, f i v) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hint i)
  apply le_of_mul_le_mul_left _ hN
  calc
    Count n * 1 = ∫ v, Count n * F v ∂μ := by
      rw [integral_const_mul, hf.mass]
    _ ≤ ∫ v, ∑ i : Idx n, f i v ∂μ := by
      refine integral_mono_ae (hF.const_mul (Count n)) hsum ?_
      filter_upwards [he, hf.nonneg] with v hv hfv
      change Count n * F v ≤ ∑ i : Idx n, ‖v i‖ ^ (2 * k) * F v
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (moment_sum_lower v hv hE hk) hfv
    _ = ∑ i : Idx n, (∫ v, f i v ∂μ) := by
      exact integral_finsetSum Finset.univ (fun i _ => hint i)
    _ = Count n * moment μ F k := by
      simp_rw [hcoord]
      simp [Idx, Count]

end KacRelaxation
