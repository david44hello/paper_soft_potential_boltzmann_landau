-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem shell_lipschitz {n : ℕ} {f : Gas n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x : Gas n, energy x = 3*Count n → ‖fderiv ℝ f x‖ ≤ K) ∧
      ∀ x y : Gas n, energy x = 3*Count n → energy y = 3*Count n →
        |f x - f y| ≤ K * ‖x - y‖ := by
  let r := Real.sqrt (3 * Count n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hmem : ∀ x : Gas n, energy x = 3 * Count n →
      x ∈ Metric.closedBall (0 : Gas n) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    intro i
    dsimp only [r]
    apply Real.le_sqrt_of_sq_le
    rw [← hx]
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    (hf.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : Gas n) r).image hc).bddAbove
  have hbound : ∀ z ∈ Metric.closedBall (0 : Gas n) r,
      ‖fderiv ℝ f z‖ ≤ max C 0 := by
    intro z hz
    exact le_trans (hC ⟨z, hz, rfl⟩) (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, fun x hx => hbound x (hmem x hx), ?_⟩
  intro x y hx hy
  rw [← Real.norm_eq_abs]
  apply (convex_closedBall (0 : Gas n) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hbound
  all_goals apply hmem <;> assumption

end KacRelaxation.Soft
