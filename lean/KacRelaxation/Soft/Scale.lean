-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem shell_radius {x : Gas 1} (hx : energy x = 3 * Count 1)
    (i j : Idx 1) (hij : i ≠ j) {e : ℝ} (he : 0 < e) :
    (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖x k‖ ^ 2)
    (Finset.subset_univ ({i,j} : Finset (Idx 1))) (fun _ _ _ => sq_nonneg _)
  change ∑ k ∈ ({i,j} : Finset (Idx 1)), ‖x k‖ ^ 2 ≤ energy x at hsum
  rw [hx, Finset.sum_pair hij] at hsum
  norm_num [Count] at hsum
  have hpair : ‖x i - x j‖^2 ≤ 18 := by
    nlinarith [norm_sub_le (x i) (x j), norm_nonneg (x i - x j),
      sq_nonneg (‖x i‖ - ‖x j‖)]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

theorem absorb {e γ A D : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    A * log (1 + (2*e)^(|γ|/2) * D) ≤
      A * D + |γ| * A / 2 * log (2*e+1) + A * log 2 := by
  let r := |γ|/2
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : 1 ≤ (2*e+1)^r := Real.one_le_rpow (by linarith) hr
  have h2 : (2*e)^r ≤ (2*e+1)^r :=
    Real.rpow_le_rpow (by positivity) (by linarith) hr
  have h3 : 1 + (2*e)^r * D ≤ 2 * (2*e+1)^r * (1+D) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hD, mul_le_mul_of_nonneg_right h1 hD]
  have hlog := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity)] at hlog
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + D by positivity)
  dsimp [r] at hlog
  linarith only [mul_le_mul_of_nonneg_left hlog hA, mul_le_mul_of_nonneg_left h4 hA]

end KacRelaxation.Soft
