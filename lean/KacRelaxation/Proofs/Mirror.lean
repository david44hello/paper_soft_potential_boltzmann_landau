-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PowerPair
public import KacRelaxation.Proofs.GasBalance

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry

theorem mirror_norm {a : V} (ha : a ≠ 0) (u : V) : ‖mirror a u‖ = ‖u‖ := by
  have hr := norm_ne_zero_iff.mpr ha
  have h : ‖mirror a u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [mirror, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left]
    field_simp
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem mirror_angle {a : V} (ha : a ≠ 0) (u : V) : angle a (mirror a u) = angle a u := by
  have hr := norm_ne_zero_iff.mpr ha
  have he : inner ℝ a (mirror a u) = inner ℝ a u := by
    rw [mirror, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [angle, he, mirror_norm ha, angle]

private theorem pair_dot (v w : V) :
    inner ℝ (v+w) (v-w) = ‖v‖^2 - ‖w‖^2 := by
  rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_comm w v,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem post_sq (v w u : V) (hu : ‖u‖ = 1) :
    ‖post v w u‖ ^ 2 = (‖v‖^2 + ‖w‖^2 + ‖v-w‖ * inner ℝ (v+w) u)/2 := by
  have hd := pair_dot (post v w u) (post v w (-u))
  rw [post_momentum, pair_relative, real_inner_smul_right] at hd
  linarith only [hd, post_energy v w u hu]

theorem mirror_dot {v w : V} (h : v-w ≠ 0) {u : V} (hu : ‖u‖ = 1) :
    ‖v-w‖ * inner ℝ (v+w) (mirror (v-w) u) =
      2*(‖v‖^2 - ‖w‖^2)*cos (angle (v-w) u) - ‖v-w‖ * inner ℝ (v+w) u := by
  have hr := norm_ne_zero_iff.mpr h
  rw [mirror, inner_sub_right, real_inner_smul_right, pair_dot, cos_angle, hu, mul_one]
  field_simp

theorem fraction_bounds (θ : ℝ) :
    0 ≤ fraction θ ∧ fraction θ ≤ 1/2 ∧ 1 - cos θ ^ 2 ≤ 4 * fraction θ := by
  unfold fraction
  refine ⟨by linarith [Real.abs_cos_le_one θ], by linarith [abs_nonneg (cos θ)], ?_⟩
  nlinarith only [sq_abs (cos θ), sq_nonneg (1 - |cos θ|)]

theorem transverse_fraction {v w u : V} (h : v - w ≠ 0) (hu : ‖u‖ = 1)
    (hg : (‖v-w‖ ^ 2 * inner ℝ (v+w) u - inner ℝ (v+w) (v-w) * inner ℝ (v-w) u)^2 ≤
      (4 * ‖v‖ ^ 2 * ‖w‖ ^ 2) * (‖v-w‖ ^ 2 - (inner ℝ (v-w) u)^2)) :
    ((‖v-w‖ * inner ℝ (v+w) u - (‖v‖^2 - ‖w‖^2)*cos (angle (v-w) u))/2)^2 ≤
      4 * fraction (angle (v-w) u) * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hr := norm_pos_iff.mpr h
  have he : inner ℝ (v-w) u = ‖v-w‖ * cos (angle (v-w) u) := by
    rw [cos_angle, hu, mul_one]
    field_simp
  rw [pair_dot, he] at hg
  refine le_trans (b := (1 - cos (angle (v-w) u) ^ 2) * ‖v‖ ^ 2 * ‖w‖ ^ 2) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (fraction_bounds _).2.2 (sq_nonneg _)) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖v-w‖ ^ 2 by positivity)
  linarith only [hg]

end KacRelaxation
