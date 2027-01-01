-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

theorem squared_differences (x : Gas n) (hx : ∑ i, x i = 0) (a : V) :
    (∑ j, ‖a - x j‖^2) = Count n * ‖a‖^2 + energy x := by
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← inner_sum, hx, inner_zero_right, mul_zero, sub_zero, energy,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  <;> ring

theorem difference_dot {x g : Gas n} (hx : ∑ i, x i = 0) (hg : centeredTangent x g) (a c : V) :
    (∑ j, inner ℝ (a - x j) (c - g j)) = Count n * inner ℝ a c := by
  simp only [inner_sub_right, inner_sub_left, Finset.sum_sub_distrib,
    ← inner_sum, ← sum_inner, hx, hg.1, inner_zero_right, inner_zero_left, hg.2,
    sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]

private theorem minors_formula {x g : Gas n} (hx : ∑ i, x i = 0)
    (hg : centeredTangent x g) (i : Idx n) :
    (∑ j, ∑ k, minorSq x g i j k) =
      2 * ((Count n * ‖x i‖^2 + energy x)*(Count n * ‖g i‖^2 + energy g) -
        (Count n * inner ℝ (x i) (g i))^2) := by
  simp only [minorSq, wedgeSq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, squared_differences x hx, squared_differences g hg.1,
    difference_dot hx hg]
  ring

private theorem minors_bound (a c : V) {X G N : ℝ} (hX : 0 ≤ X) (hG : 0 ≤ G)
    (hn : 0 ≤ N) :
    2 * (X*G) ≤ 2 * ((N*‖a‖^2+X)*(N*‖c‖^2+G) - (N * inner ℝ a c)^2) := by
  have hcs : (inner ℝ a c)^2 ≤ ‖a‖^2 * ‖c‖^2 := by
    have h := sq_le_sq.mpr (show |inner ℝ a c| ≤ |‖a‖*‖c‖| by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        using (norm_inner_le_norm (𝕜 := ℝ) a c))
    rwa [mul_pow] at h
  linarith only [mul_le_mul_of_nonneg_left hcs (sq_nonneg N),
    mul_nonneg (mul_nonneg hn (sq_nonneg ‖a‖)) hG,
    mul_nonneg (mul_nonneg hn (sq_nonneg ‖c‖)) hX]

theorem minor_lower {x g : Gas n} (hx : ∑ i, x i = 0)
    (he : energy x = 3 * Count n) (hg : centeredTangent x g) :
    6 * Count n ^ 2 * energy g ≤ ∑ i, ∑ j, ∑ k, minorSq x g i j k := by
  have hn : 0 < Count n := by unfold Count; positivity
  have hG : 0 ≤ energy g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ _i : Idx n, 2 * (energy x * energy g) := by
      rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold Count
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [minors_formula hx hg]
      exact minors_bound _ _ (by rw [he]; positivity) hG hn.le

end KacRelaxation
