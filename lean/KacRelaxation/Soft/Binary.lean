-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.PolarProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {F : Gas n → ℝ}

theorem binary_local (hf : Density (πN n) F) (hi : FiniteH (πN n) F)
    {B A : Set (Gas n)} (hb : MeasurableSet B) (ha : MeasurableSet A) (hsub : A ⊆ B)
    (r : ℝ) (hs : ENNReal.ofReal (exp (r * Count n)) * πN n A ≤ 2) :
    r * (∫ x in A, F x ∂πN n) ≤
      (∫ x in B, F x * log (F x) ∂πN n) / Count n + 3 / Count n := by
  let _ := gas_probability n
  let u := fun x => F x * log (F x)
  let t := r * Count n
  have hN : 0 < Count n := by unfold Count; positivity
  have hi' : Integrable (B.indicator u) (πN n) := hi.indicator hb
  have hf' := (density_integrable hf).indicator ha
  have ha' := (integrable_const (μ:=πN n) (exp t)).indicator ha
  have hj : Integrable (fun x => B.indicator u x + A.indicator (fun _ => exp t) x) (πN n) := hi'.add ha'
  have h : (∫ x, t * A.indicator F x ∂πN n) ≤
      ∫ x, B.indicator u x + A.indicator (fun _ => exp t) x + 1 ∂πN n := by
    apply integral_mono_ae (hf'.const_mul t) ((hi'.add ha').add (integrable_const 1))
    filter_upwards [hf.nonneg] with x hx
    simp only [Pi.add_apply]
    by_cases h : x ∈ A
    · rw [indicator_of_mem h,indicator_of_mem (hsub h),indicator_of_mem h]
      unfold u
      rcases hx.eq_or_lt with hz | hp
      · rw [← hz,zero_mul,mul_zero]
        positivity
      have hu := Real.log_le_sub_one_of_pos (show 0 < exp t / F x by positivity)
      rw [Real.log_div (exp_pos _).ne' hp.ne',Real.log_exp] at hu
      have hu' := mul_le_mul_of_nonneg_right hu hp.le
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hu'
      nlinarith
    rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero,add_zero]
    by_cases h' : x ∈ B
    · rw [indicator_of_mem h']
      have hu := InformationTheory.klFun_nonneg hx
      unfold InformationTheory.klFun at hu
      unfold u
      linarith
    rw [indicator_of_notMem h']
    norm_num
  rw [integral_const_mul,integral_indicator ha,
    integral_add hj (integrable_const _),integral_add hi' ha',
    integral_indicator hb,integral_indicator ha,setIntegral_const,integral_const] at h
  have hh := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ∞) hs
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at hh
  simp only [smul_eq_mul,Measure.real,measure_univ,ENNReal.toReal_one,mul_one,u,t] at h
  rw [show (2:ℝ≥0∞).toReal = 2 by norm_num] at hh
  rw [← add_div,le_div_iff₀ hN]
  linarith only [h,hh]

end KacRelaxation.Soft
