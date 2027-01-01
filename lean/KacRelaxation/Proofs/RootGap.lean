-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem root_variance {f : Ω → ℝ} (hf : Density μ f) :
    Integrable (fun x => (√(f x) - 1)^2) μ ∧
    (∫ x, (√(f x) - 1)^2 ∂μ) ≤
      2 * ∫ x, (√(f x) - ∫ y, √(f y) ∂μ)^2 ∂μ := by
  let u := fun x => √(f x)
  have h2 : Integrable (fun x => (u x)^2) μ := by
    refine (density_integrable hf).congr ?_
    filter_upwards [hf.nonneg] with x hx
    exact (sq_sqrt hx).symm
  have h1 : Integrable u μ := by
    refine ((density_integrable hf).add (integrable_const (1:ℝ))).mono'
      hf.meas.sqrt.aestronglyMeasurable ?_
    filter_upwards [hf.nonneg] with x hx
    change ‖√(f x)‖ ≤ f x + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    nlinarith [sq_sqrt hx, sq_nonneg (√(f x)-1)]
  let m := ∫ x, u x ∂μ
  have he (a : ℝ) : Integrable (fun x => (u x-a)^2) μ ∧
      (∫ x, (u x-a)^2 ∂μ) = 1 - 2*a*m + a^2 := by
    have hsq : (fun x => (u x-a)^2) = fun x => (u x)^2 - 2*a*u x + a^2 := by
      funext x; ring
    rw [hsq]
    have ha : Integrable (fun x => (u x)^2 - 2*a*u x) μ := h2.sub (h1.const_mul _)
    refine ⟨ha.add (integrable_const _),?_⟩
    have h2' : (∫ x, u x ^ 2 ∂μ) = 1 := by
      refine Eq.trans (integral_congr_ae ?_) hf.mass
      filter_upwards [hf.nonneg] with x hx
      exact sq_sqrt hx
    rw [integral_add ha (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_sub h2 (h1.const_mul _), integral_const_mul, h2']
  refine ⟨(he 1).1,?_⟩
  change (∫ x, (u x-1)^2 ∂μ) ≤ 2 * ∫ x, (u x-m)^2 ∂μ
  have hm : 0 ≤ m := integral_nonneg (fun _ => sqrt_nonneg _)
  have hm1 : m ≤ 1 := by
    have := (integral_nonneg (μ:=μ) (fun x => sq_nonneg (u x-1))).trans_eq (he 1).2
    linarith
  rw [(he 1).2,(he m).2]
  nlinarith

private lemma root_diss_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
    (√x - √y)^2 ≤ (x-y)*(log x - log y) := by
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hl
  have hl' : x-y ≤ (log x-log y)*x := by
    have := mul_le_mul_of_nonneg_right hl hx.le
    rw [sub_mul (y/x), div_mul_cancel₀ _ hx.ne'] at this
    linarith
  have hsq : (√x - √y)^2*x ≤ (x-y)^2 := by
    calc
      _ ≤ (√x - √y)^2 * (√x + √y)^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith [sq_sqrt hx.le, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
      _ = _ := by
        rw [← mul_pow, show (√x - √y)*(√x + √y) = x - y by
          nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]]
  apply (mul_le_mul_iff_left₀ hx).mp
  linarith [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h)]

theorem root_diss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal ((√x - √y)^2) ≤ diss x y := by
  unfold diss
  split
  next h => simp [h]
  split
  · exact le_top
  next h =>
    have hx0 : 0 < x := hx.lt_of_ne (Ne.symm fun he => h (Or.inl he))
    have hy0 : 0 < y := hy.lt_of_ne (Ne.symm fun he => h (Or.inr he))
    apply ENNReal.ofReal_le_ofReal
    rcases le_total x y with ht|ht
    · nlinarith [root_diss_order hy0 hx0 ht]
    · exact root_diss_order hx0 hy0 ht

end KacRelaxation
