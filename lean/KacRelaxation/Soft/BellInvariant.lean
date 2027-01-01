-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem bell_collision (u v w a : V) (t : ℝ) (ha : ‖a‖ = 1) :
    bell u t (post v w a) * bell u t (post v w (-a)) = bell u t v * bell u t w := by
  have hm : inner ℝ (post v w a) u + inner ℝ (post v w (-a)) u =
      inner ℝ v u + inner ℝ w u := by
    rw [← inner_add_left, ← inner_add_left, post_momentum]
  have he : -‖post v w a - u‖^2 + -‖post v w (-a) - u‖^2 =
      -‖v - u‖^2 + -‖w - u‖^2 := by
    simp only [norm_sub_sq_real]
    linarith only [hm, post_energy v w a ha]
  unfold bell
  conv_lhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, he]
  conv_rhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div]

theorem bell_peak_bound (v : V) {t : ℝ} (ht : t ∈ Icc (9/10:ℝ) (3/2)) :
    bell 0 t v ≤ 1 * exp (-‖v‖^2/3) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hb : 1 ≤ 2 * π * t := by
    nlinarith [Real.pi_gt_three, ht.1]
  have hp : (2 * π * t)^(-3/2 : ℝ) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ)^(-3/2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by norm_num)
      _ = 1 := Real.one_rpow _
  unfold bell
  rw [sub_zero]
  refine mul_le_mul hp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_one
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * t) (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonpos_left (by linarith [ht.2]) (neg_nonpos.mpr (sq_nonneg _))

end KacRelaxation.Soft
