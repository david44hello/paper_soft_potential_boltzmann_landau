-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℝ}

/-- Mass of levels above exp t. -/
def massAbove (μ : Measure Ω) (F : Ω → ℝ) (t : ℝ) :=
  ∫⁻ x in {x | exp t < F x}, ENNReal.ofReal (F x) ∂μ

private lemma tail_entropy_lower {x : ℝ} (hx : 0 ≤ x) :
    -1 ≤ x * log x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at hi
    have hm := mul_le_mul_of_nonneg_left hi hx
    rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one, mul_neg] at hm
    linarith

private lemma tail_exp_lintegral {A b : ℝ} (ha : 0 ≤ A) (hb : 0 < b) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (A * exp (-b*t))) =
      ENNReal.ofReal (A / b) := by
  have he : (∫ t in Ioi (0 : ℝ), exp (-b*t)) = 1 / b := by
    rw [integral_exp_mul_Ioi] <;> simp [hb, div_eq_mul_inv]
  have hi : Integrable (fun t : ℝ => exp (-b*t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (one_div_pos.mpr hb).ne he
  have hiA : Integrable (fun t : ℝ => A * exp (-b*t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    hi.const_mul A
  have hnA : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ A * exp (-b*t) :=
    ae_of_all _ fun t => mul_nonneg ha (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hiA hnA, integral_const_mul,
    he, ← mul_div_assoc, mul_one]

private lemma tail_law_probability (hf : Density μ F) :
    IsProbabilityMeasure (law μ F) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable hf) hf.nonneg,
    hf.mass, ENNReal.ofReal_one]

private lemma tail_level_eq {T t : ℝ} (ht : 0 ≤ T) (hp : 0 < t) :
    {x | t < max 0 (log (max 0 (F x)) - T)} =
      {x | exp (t + T) < F x} := by
  ext x
  simp only [mem_setOf_eq, lt_max_iff, not_lt.mpr hp.le, false_or,
    lt_sub_iff_add_lt]
  rcases lt_or_ge 0 (F x) with hx | hx
  · rw [max_eq_right hx.le, Real.lt_log_iff_exp_lt hx]
  · rw [max_eq_left hx, Real.log_zero]
    exact iff_of_false (not_lt.mpr (add_nonneg hp.le ht))
      (not_lt.mpr (hx.trans (Real.exp_pos _).le))

private lemma tail_lintegral_bound (hf : Density μ F) {A b T : ℝ}
    (ha : 0 ≤ A) (hb : 0 < b) (ht : 0 ≤ T)
    (h : ∀ t, 0 ≤ t → massAbove μ F (t+T) ≤ ENNReal.ofReal (A * exp (-b*t))) :
    (∫⁻ x, ENNReal.ofReal (F x * max 0 (log (F x) - T)) ∂μ) ≤
      ENNReal.ofReal (A / b) := by
  letI : IsProbabilityMeasure (law μ F) := tail_law_probability hf
  let g : Ω → ℝ := fun x => max 0 (log (max 0 (F x)) - T)
  have hF := hf.meas
  have hg : Measurable g := by
    unfold g
    fun_prop
  have hg0 : 0 ≤ᵐ[law μ F] g :=
    ae_of_all _ fun x => le_max_left _ _
  have hlev (t : ℝ) (hp : 0 < t) :
      {x | t < g x} = {x | exp (t + T) < F x} :=
    tail_level_eq ht hp
  calc
    (∫⁻ x, ENNReal.ofReal (F x * max 0 (log (F x) - T)) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (F x) * ENNReal.ofReal (g x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf.nonneg] with x hx
      simp only [g, max_eq_right hx, ENNReal.ofReal_mul hx]
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂law μ F := by
      unfold law
      symm
      apply lintegral_withDensity_eq_lintegral_mul <;> fun_prop
    _ = ∫⁻ t in Ioi (0 : ℝ), law μ F {x | t < g x} := by
      apply MeasureTheory.lintegral_eq_lintegral_meas_lt
      all_goals
        first
        | exact hg0
        | exact hg.aemeasurable
        | exact hg
        | exact hg.aestronglyMeasurable
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (A * exp (-b*t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hp
      have hp' : 0 < t := hp
      have hs : MeasurableSet {x | exp (t + T) < F x} :=
        measurableSet_lt measurable_const hF
      rw [hlev t hp', law, withDensity_apply _ hs]
      exact h t hp'.le
    _ = ENNReal.ofReal (A / b) := tail_exp_lintegral ha hb

/-- Layer cake for the positive logarithm, including the finiteness assertion. -/
theorem log_tail (hf : Density μ F) {A b T : ℝ} (ha : 0 ≤ A) (hb : 0 < b) (ht : 0 ≤ T)
    (h : ∀ t, 0 ≤ t → massAbove μ F (t+T) ≤ ENNReal.ofReal (A * exp (-b*t))) :
    Integrable (fun x => F x * max 0 (log (F x) - T)) μ ∧
    (∫ x, F x * max 0 (log (F x) - T) ∂μ) ≤ A / b := by
  have hbound := tail_lintegral_bound hf ha hb ht h
  have hF := hf.meas
  have hm : Measurable (fun x => F x * max 0 (log (F x) - T)) := by
    fun_prop
  have hn : ∀ᵐ x ∂μ, 0 ≤ F x * max 0 (log (F x) - T) := by
    filter_upwards [hf.nonneg] with x hx
    exact mul_nonneg hx (le_max_left _ _)
  have hi : Integrable (fun x => F x * max 0 (log (F x) - T)) μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hn).2
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg ha hb.le)).mp hbound

theorem entropy_from_log_tail (hf : Density μ F) {A b T : ℝ} (ha : 0 ≤ A) (hb : 0 < b) (ht : 0 ≤ T)
    (h : ∀ t, 0 ≤ t → massAbove μ F (t+T) ≤ ENNReal.ofReal (A * exp (-b*t))) :
    FiniteH μ F ∧ H μ F ≤ T + A / b := by
  obtain ⟨hi, htail⟩ := log_tail hf ha hb ht h
  let u : Ω → ℝ := fun x => F x * T + F x * max 0 (log (F x) - T)
  have hiF := density_integrable hf
  have hiu : Integrable u μ := (hiF.mul_const T).add hi
  have hu : (fun x => F x * log (F x)) ≤ᵐ[μ] u := by
    filter_upwards [hf.nonneg] with x hx
    change F x * log (F x) ≤ F x * T + F x * max 0 (log (F x) - T)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hx
    linarith [le_max_right (0 : ℝ) (log (F x) - T)]
  have hF := hf.meas
  have hm : Measurable (fun x => F x * log (F x)) := by
    fun_prop
  have hfin : Integrable (fun x => F x * log (F x)) μ := by
    refine (hiu.add (integrable_const (1 : ℝ))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hf.nonneg, hu] with x hx hux
    change ‖F x * log (F x)‖ ≤ u x + 1
    change F x * log (F x) ≤ u x at hux
    have hnu : 0 ≤ u x :=
      add_nonneg (mul_nonneg hx ht) (mul_nonneg hx (le_max_left _ _))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [tail_entropy_lower hx], by linarith⟩
  refine ⟨hfin, ?_⟩
  unfold H
  refine (integral_mono_ae hfin hiu hu).trans ?_
  change (∫ x, F x * T + F x * max 0 (log (F x) - T) ∂μ) ≤ T + A / b
  rw [integral_add (hiF.mul_const T) hi, integral_mul_const, hf.mass, one_mul]
  linarith

end KacRelaxation.Soft
