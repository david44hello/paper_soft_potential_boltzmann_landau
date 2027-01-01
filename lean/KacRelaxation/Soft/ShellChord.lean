-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ} {i j : Idx n}

private lemma energy_sub_eq_pair (h : i ≠ j) (x y : Gas n)
    (hxy : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    energy x - energy y =
      (‖x i‖ ^ 2 + ‖x j‖ ^ 2) - (‖y i‖ ^ 2 + ‖y j‖ ^ 2) := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ ({i, j} : Finset (Idx n)), (‖x k‖ ^ 2 - ‖y k‖ ^ 2) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      have hki : k ≠ i := fun e => hk (by simp [e])
      have hkj : k ≠ j := fun e => hk (by simp [e])
      rw [hxy k hki hkj, sub_self]
    _ = _ := by
      rw [Finset.sum_pair h]
      ring

private lemma norm_half_sq (v : V) :
    ‖(1 / 2 : ℝ) • v‖ ^ 2 = ‖v‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

private lemma norm_scaled_unit (v u : V) (hu : ‖u‖ = 1) :
    ‖‖v‖ • u‖ = ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hu, mul_one]

private lemma relative_chord (v u : V) (hu : ‖u‖ = 1) :
    ‖v - ‖v‖ • u‖ ^ 2 = 2 * ‖v‖ ^ 2 * (1 - cosine v u) := by
  have hc : ‖v‖ * cosine v u = inner ℝ v u := by
    by_cases hv : v = 0
    · simp [hv]
    · unfold cosine
      rw [real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_scaled_unit v u hu, ← hc]
  ring

private lemma post_chord (a b u : V) (hu : ‖u‖ = 1) :
    ‖a - post a b u‖ ^ 2 + ‖b - post a b (-u)‖ ^ 2 =
      ‖a - b‖ ^ 2 * (1 - cosine (a - b) u) := by
  have hi : a - post a b u =
      (1 / 2 : ℝ) • (a - b - ‖a - b‖ • u) := by
    unfold post
    module
  have hj : b - post a b (-u) =
      -((1 / 2 : ℝ) • (a - b - ‖a - b‖ • u)) := by
    unfold post
    rw [smul_neg]
    module
  rw [hi, hj, norm_neg, norm_half_sq, relative_chord (a - b) u hu]
  ring

private lemma post_energy (a b u : V) (hu : ‖u‖ = 1) :
    ‖post a b u‖ ^ 2 + ‖post a b (-u)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  unfold post
  rw [smul_neg, ← sub_eq_add_neg, norm_half_sq, norm_half_sq]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_scaled_unit (a - b) u hu,
    norm_add_sq_real, norm_sub_sq_real]
  ring

theorem collision_chord (h : i ≠ j) (x : Gas n) (u : V) (hu : ‖u‖ = 1) :
    energy (x - changePair i j x u) = ‖x i - x j‖^2 * (1-cosine (x i-x j) u) := by
  have hp := energy_sub_eq_pair h (x - changePair i j x u) (0 : Gas n) (by
    intro k hki hkj
    simp [changePair, hki, hkj])
  have hz : energy (0 : Gas n) = 0 := by
    simp [energy]
  calc
    energy (x - changePair i j x u) =
        ‖x i - post (x i) (x j) u‖ ^ 2 +
          ‖x j - post (x i) (x j) (-u)‖ ^ 2 := by
      simpa [hz, changePair, h] using hp
    _ = _ := post_chord (x i) (x j) u hu

theorem collision_energy (h : i ≠ j) (x : Gas n) (u : V) (hu : ‖u‖ = 1) :
    energy (changePair i j x u) = energy x := by
  have hp := energy_sub_eq_pair h (changePair i j x u) x (by
    intro k hki hkj
    simp [changePair, hki, hkj])
  apply sub_eq_zero.mp
  rw [hp]
  simp only [changePair, Function.update_of_ne h, Function.update_self]
  rw [post_energy (x i) (x j) u hu, sub_self]

theorem shell_difference (x y : Gas n) : ‖x-y‖^2 ≤ energy (x-y) := by
  have he : 0 ≤ energy (x - y) := by
    unfold energy
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : ‖x - y‖ ≤ √(energy (x - y)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have hk : ‖(x - y) k‖ ^ 2 ≤ energy (x - y) := by
      unfold energy
      exact Finset.single_le_sum (f := fun l => ‖(x - y) l‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hk
  calc
    ‖x - y‖ ^ 2 ≤ (√(energy (x - y))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = energy (x - y) := Real.sq_sqrt he

end KacRelaxation.Soft
