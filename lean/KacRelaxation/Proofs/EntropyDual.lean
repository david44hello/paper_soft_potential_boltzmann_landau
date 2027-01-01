-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem eta_tangent {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    s*x + 1 ≤ eta x + exp s := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · subst x
    simp only [eta, mul_zero, zero_mul, sub_zero, zero_add]
    linarith [Real.exp_pos s]
  · have ht := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (s - log x)) hx
    rw [Real.exp_sub, Real.exp_log hxpos, div_mul_cancel₀ _ hxpos.ne'] at ht
    unfold eta
    linarith only [ht]

end Tightening

end KacRelaxation
