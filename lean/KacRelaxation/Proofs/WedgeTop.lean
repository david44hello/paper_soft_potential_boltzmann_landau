-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma inner_self_sq (x : V) : inner ℝ x x = ‖x‖ ^ 2 := by
  have h := norm_sub_sq_real x x
  rw [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num] at h
  linarith

private lemma norm_smul_sq (d : ℝ) (a : V) : ‖d • a‖ ^ 2 = d ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma wedgeSq_shift (a b c e : V) (d : ℝ) :
    wedgeSq a b (c - d • a) (e - d • b) = wedgeSq a b c e := by
  unfold wedgeSq
  rw [norm_sub_sq_real e (d • b), norm_sub_sq_real c (d • a)]
  simp only [norm_smul_sq, inner_sub_right, inner_smul_right, inner_self_sq]
  have hca : inner ℝ c a = inner ℝ a c := real_inner_comm _ _
  have heb : inner ℝ e b = inner ℝ b e := real_inner_comm _ _
  rw [hca, heb]
  ring

private lemma wedgeSq_le (a b c e : V) :
    wedgeSq a b c e ≤ 2 * (‖a‖ ^ 2 * ‖e‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
  unfold wedgeSq
  have hac : |inner ℝ a c| ≤ ‖a‖ * ‖c‖ := abs_real_inner_le_norm a c
  have hbe : |inner ℝ b e| ≤ ‖b‖ * ‖e‖ := abs_real_inner_le_norm b e
  have hprod : -(inner ℝ a c * inner ℝ b e) ≤ (‖a‖ * ‖e‖) * (‖b‖ * ‖c‖) := by
    calc -(inner ℝ a c * inner ℝ b e)
        ≤ |inner ℝ a c * inner ℝ b e| := neg_le_abs _
      _ = |inner ℝ a c| * |inner ℝ b e| := abs_mul _ _
      _ ≤ (‖a‖ * ‖c‖) * (‖b‖ * ‖e‖) :=
          mul_le_mul hac hbe (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖a‖ * ‖e‖) * (‖b‖ * ‖c‖) := by ring
  have hsq : 2 * ((‖a‖ * ‖e‖) * (‖b‖ * ‖c‖)) ≤ ‖a‖ ^ 2 * ‖e‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
    have h0 : 0 ≤ (‖a‖ * ‖e‖ - ‖b‖ * ‖c‖) ^ 2 := sq_nonneg _
    have h1 : (‖a‖ * ‖e‖ - ‖b‖ * ‖c‖) ^ 2 =
        ‖a‖ ^ 2 * ‖e‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2 - 2 * ((‖a‖ * ‖e‖) * (‖b‖ * ‖c‖)) := by ring
    linarith
  have h2 : -(2 * inner ℝ a c * inner ℝ b e) ≤ ‖a‖ ^ 2 * ‖e‖ ^ 2 + ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
    have hrew : -(2 * inner ℝ a c * inner ℝ b e) = 2 * -(inner ℝ a c * inner ℝ b e) := by ring
    linarith
  linarith

private lemma norm_sub_sq_le (a b : V) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 := norm_sub_sq_real a b
  have h2 := norm_add_sq_real a b
  have h3 : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _
  linarith

private lemma norm_diff_sq_le_two_tripleSq {n : ℕ} (u : Gas n) (j : Idx n)
    (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ‖u 0 - u j‖ ^ 2 ≤ 2 * tripleSq u := by
  unfold tripleSq
  rcases hj with rfl | rfl | rfl
  · rw [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num]
    linarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖, sq_nonneg ‖u 2‖]
  · linarith [norm_sub_sq_le (u 0) (u 1), sq_nonneg ‖u 2‖]
  · linarith [norm_sub_sq_le (u 0) (u 2), sq_nonneg ‖u 1‖]

private lemma norm_diff_sq_le_two_tripleEnergy {n : ℕ} (x : Gas n) (j : Idx n)
    (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ‖x 0 - x j‖ ^ 2 ≤ 2 * tripleEnergy x := by
  have hsub : x 0 - x j = (x 0 - tripleMean x) - (x j - tripleMean x) := by abel
  rw [hsub]
  exact norm_diff_sq_le_two_tripleSq (fun i => x i - tripleMean x) j hj

private lemma minorSq_angularGrad {n : ℕ} (x g : Gas n) (i j k : Idx n) :
    minorSq x (angularGrad x g) i j k = minorSq x g i j k := by
  let p : Idx n → V := fun l => x l - tripleMean x
  let z : Idx n → V := fun l => g l - tripleMean g
  let d : ℝ := (inner ℝ (p 0) (z 0) + inner ℝ (p 1) (z 1) + inner ℝ (p 2) (z 2)) / tripleEnergy x
  have hsub : ∀ l : Idx n,
      angularGrad x g i - angularGrad x g l = (g i - g l) - d • (x i - x l) := by
    intro l
    change (z i - d • p i) - (z l - d • p l) = (g i - g l) - d • (x i - x l)
    simp only [p, z, smul_sub]
    abel
  unfold minorSq
  rw [hsub j, hsub k]
  exact wedgeSq_shift (x i - x j) (x i - x k) (g i - g j) (g i - g k) d

theorem minor_upper {n : ℕ} (x g : Gas n) (j k : Idx n)
    (hj : j = 0 ∨ j = 1 ∨ j = 2) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    minorSq x g 0 j k ≤ 16 * tripleEnergy x * orbitSquare x g := by
  rw [← minorSq_angularGrad x g 0 j k]
  have hw : minorSq x (angularGrad x g) 0 j k ≤
      2 * (‖x 0 - x j‖ ^ 2 * ‖angularGrad x g 0 - angularGrad x g k‖ ^ 2 +
           ‖x 0 - x k‖ ^ 2 * ‖angularGrad x g 0 - angularGrad x g j‖ ^ 2) :=
    wedgeSq_le _ _ _ _
  have hxj : ‖x 0 - x j‖ ^ 2 ≤ 2 * tripleEnergy x := norm_diff_sq_le_two_tripleEnergy x j hj
  have hxk : ‖x 0 - x k‖ ^ 2 ≤ 2 * tripleEnergy x := norm_diff_sq_le_two_tripleEnergy x k hk
  have hgj : ‖angularGrad x g 0 - angularGrad x g j‖ ^ 2 ≤ 2 * orbitSquare x g :=
    norm_diff_sq_le_two_tripleSq (angularGrad x g) j hj
  have hgk : ‖angularGrad x g 0 - angularGrad x g k‖ ^ 2 ≤ 2 * orbitSquare x g :=
    norm_diff_sq_le_two_tripleSq (angularGrad x g) k hk
  have h1 : ‖x 0 - x j‖ ^ 2 * ‖angularGrad x g 0 - angularGrad x g k‖ ^ 2 ≤
      (2 * tripleEnergy x) * (2 * orbitSquare x g) :=
    mul_le_mul hxj hgk (sq_nonneg _) (le_trans (sq_nonneg _) hxj)
  have h2 : ‖x 0 - x k‖ ^ 2 * ‖angularGrad x g 0 - angularGrad x g j‖ ^ 2 ≤
      (2 * tripleEnergy x) * (2 * orbitSquare x g) :=
    mul_le_mul hxk hgj (sq_nonneg _) (le_trans (sq_nonneg _) hxk)
  have h16 : 2 * ((2 * tripleEnergy x) * (2 * orbitSquare x g) +
      (2 * tripleEnergy x) * (2 * orbitSquare x g)) =
      16 * tripleEnergy x * orbitSquare x g := by ring
  linarith

end KacRelaxation
