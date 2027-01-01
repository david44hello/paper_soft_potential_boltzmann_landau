-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem cap_lower {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : r^2/16 ≤ (1 - cos r)/2 := by
  have hx : 0 ≤ r / 2 := by positivity
  have hx' : r / 2 ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hj : 2 / π * (r / 2) ≤ sin (r / 2) := by
    apply Real.mul_le_sin <;> first | exact hx | exact hx' | exact ⟨hx, hx'⟩
  have hc : (1 : ℝ) / 2 ≤ 2 / π := by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_four]
  have hs : r / 4 ≤ sin (r / 2) := by
    calc
      r / 4 = (1 / 2 : ℝ) * (r / 2) := by ring
      _ ≤ 2 / π * (r / 2) := mul_le_mul_of_nonneg_right hc hx
      _ ≤ sin (r / 2) := hj
  have hcos : cos r = cos (r / 2) * cos (r / 2) -
      sin (r / 2) * sin (r / 2) := by
    rw [← Real.cos_add, show r / 2 + r / 2 = r by ring]
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ r / 4) hs
  nlinarith only [hsq, hcos, Real.sin_sq_add_cos_sq (r / 2)]

theorem cap_uniform {K θ ν : ℝ} (hk : 0 < K) (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ t D X Y : ℝ, 0 < t → t ≤ 1 →
      0 ≤ D → 0 ≤ X → 0 ≤ Y →
      (1 - cos (θ*t))/2 * X ≤ 2 * (K * (θ*t)^(2+ν) * D) + 2 * Y →
      X ≤ A * t^ν * D + A * t^(-2:ℝ) * Y := by
  let A : ℝ := 32 * (K + 1) / θ^2
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro t D X Y ht0 ht1 hD hX hY h
  have hθt : 0 < θ * t := mul_pos ht ht0
  have hle : θ * t ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' ht0.le
  have hp : (θ * t)^ν ≤ t^ν :=
    Real.rpow_le_rpow hθt.le hle hn.le
  have hsq : (θ * t)^2 ≤ t^2 :=
    pow_le_pow_left₀ hθt.le hle 2
  have hexp : (θ * t)^(2 + ν) = (θ * t)^2 * (θ * t)^ν := by
    rw [Real.rpow_add hθt, Real.rpow_two]
  have hneg : t^(-2 : ℝ) = (t^2)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
  have hb : K * ((θ * t)^2 * (θ * t)^ν) ≤
      (K + 1) * (t^2 * t^ν) := by
    exact mul_le_mul (by linarith : K ≤ K + 1)
      (mul_le_mul hsq hp (by positivity) (by positivity))
      (by positivity) (by positivity)
  have hy : Y ≤ (K + 1) * Y := by
    nlinarith [mul_nonneg hk.le hY]
  apply le_of_mul_le_mul_left _ (show 0 < (θ * t)^2 / 16 by positivity)
  calc
    (θ * t)^2 / 16 * X
        ≤ (1 - cos (θ * t)) / 2 * X :=
      mul_le_mul_of_nonneg_right (cap_lower hθt (hle.trans ht1)) hX
    _ ≤ 2 * (K * (θ * t)^(2 + ν) * D) + 2 * Y := h
    _ ≤ 2 * ((K + 1) * (t^2 * t^ν) * D) + 2 * ((K + 1) * Y) := by
      rw [hexp]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hD) (by norm_num))
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ = (θ * t)^2 / 16 * (A * t^ν * D + A * t^(-2 : ℝ) * Y) := by
      unfold A
      rw [hneg]
      field_simp [ht.ne', ht0.ne'] <;> ring

end KacRelaxation.Soft
