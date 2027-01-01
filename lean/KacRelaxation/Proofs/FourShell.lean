-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Fourth
public import KacRelaxation.Proofs.WedgeSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem four_shell {n : ℕ} (x : Gas n) (hx : energy x = 3 * Count n) (hs : ∑ i, x i = 0) :
    0 ≤ tripleEnergy x ∧ tripleEnergy x ≤ 36 * Count n ∧
    (∀ i, tripleEnergy x ≤ fourEnergy x i ∧ fourEnergy x i ≤ 48 * Count n) ∧
    Count n * (1 + tripleEnergy x) ≤ ∑ i, fourEnergy x i := by
  have hN : 0 ≤ Count n := Nat.cast_nonneg (n + 2)
  have hsq : ∀ i : Idx n, ‖x i‖ ^ 2 ≤ 3 * Count n := fun i => by
    rw [← hx, energy]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  have hnorm : ∀ i : Idx n, ‖x i‖ ≤ √(3 * Count n) := fun i => by
    rw [← Real.sqrt_sq (norm_nonneg (x i))]
    exact Real.sqrt_le_sqrt (hsq i)
  have hmean : ‖tripleMean x‖ ≤ √(3 * Count n) := by
    rw [tripleMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have h1 : ‖x 0 + x 1 + x 2‖ ≤ ‖x 0 + x 1‖ + ‖x 2‖ := norm_add_le _ _
    have h2 : ‖x 0 + x 1‖ ≤ ‖x 0‖ + ‖x 1‖ := norm_add_le _ _
    linarith [hnorm 0, hnorm 1, hnorm 2]
  have hdist : ∀ i : Idx n, ‖x i - tripleMean x‖ ^ 2 ≤ 12 * Count n := fun i => by
    have h1 : ‖x i - tripleMean x‖ ≤ 2 * √(3 * Count n) := by
      have htri : ‖x i - tripleMean x‖ ≤ ‖x i‖ + ‖tripleMean x‖ := norm_sub_le _ _
      linarith [hnorm i, hmean]
    have h2 : ‖x i - tripleMean x‖ ^ 2 ≤ (2 * √(3 * Count n)) ^ 2 := by
      nlinarith [norm_nonneg (x i - tripleMean x)]
    have h3 : (2 * √(3 * Count n)) ^ 2 = 12 * Count n := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    linarith
  have hte : tripleEnergy x =
      ‖x 0 - tripleMean x‖ ^ 2 + ‖x 1 - tripleMean x‖ ^ 2 + ‖x 2 - tripleMean x‖ ^ 2 := rfl
  have hte_nonneg : 0 ≤ tripleEnergy x := by
    rw [hte]
    linarith [sq_nonneg ‖x 0 - tripleMean x‖, sq_nonneg ‖x 1 - tripleMean x‖,
      sq_nonneg ‖x 2 - tripleMean x‖]
  have hte_le : tripleEnergy x ≤ 36 * Count n := by
    rw [hte]
    linarith [hdist 0, hdist 1, hdist 2]
  have hfour : ∀ i, tripleEnergy x ≤ fourEnergy x i ∧ fourEnergy x i ≤ 48 * Count n := fun i => by
    refine ⟨?_, ?_⟩
    · rw [fourEnergy]
      linarith [sq_nonneg ‖x i - tripleMean x‖]
    · rw [fourEnergy]
      linarith [hte_le, hdist i, hN]
  have hsum : ∑ i, fourEnergy x i =
      Count n * tripleEnergy x + 3 / 4 * (Count n * ‖tripleMean x‖ ^ 2 + 3 * Count n) := by
    have hrev : (∑ i, ‖x i - tripleMean x‖ ^ 2) = ∑ i, ‖tripleMean x - x i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
    calc
      ∑ i, fourEnergy x i
          = ∑ i, (tripleEnergy x + 3 / 4 * ‖x i - tripleMean x‖ ^ 2) := rfl
      _ = (∑ _i : Idx n, tripleEnergy x) + ∑ i, 3 / 4 * ‖x i - tripleMean x‖ ^ 2 := by
          rw [Finset.sum_add_distrib]
      _ = Count n * tripleEnergy x + 3 / 4 * ∑ i, ‖x i - tripleMean x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      _ = Count n * tripleEnergy x + 3 / 4 * (Count n * ‖tripleMean x‖ ^ 2 + 3 * Count n) := by
          rw [hrev, squared_differences x hs (tripleMean x), hx]
  refine ⟨hte_nonneg, hte_le, hfour, ?_⟩
  rw [hsum, mul_add, mul_one]
  have hnonneg : 0 ≤ Count n * ‖tripleMean x‖ ^ 2 := mul_nonneg hN (sq_nonneg _)
  linarith

end KacRelaxation
