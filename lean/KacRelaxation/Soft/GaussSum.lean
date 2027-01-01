-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.GaussianPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma drift_nonneg {γ x : ℝ} (hx : 0 ≤ x) :
    0 ≤ drift γ x := by
  unfold drift
  exact mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_pos _).le

private lemma drift_cold {γ x : ℝ} (hγ : γ ∈ Icc (-2 : ℝ) 0)
    (hx : 0 ≤ x) (hc : x < 1000) :
    drift γ x ≤ 3000 := by
  have hp : x ^ (1 + γ / 2) ≤ 1000 := by
    calc
      _ ≤ (1000 : ℝ) ^ (1 + γ / 2) :=
        Real.rpow_le_rpow hx hc.le (by linarith [hγ.1])
      _ ≤ (1000 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ.2])
      _ = 1000 := Real.rpow_one _
  have he : exp (x / 2000) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(x / 2000))) (Real.exp_pos (x / 2000)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hhalf : (1 : ℝ) / 2 ≤ -(x / 2000) + 1 := by
      linarith
    have hl := (mul_le_mul_of_nonneg_right hhalf
      (Real.exp_pos (x / 2000)).le).trans h
    linarith only [hl]
  unfold drift
  exact (mul_le_mul hp he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

private lemma charge_linear {γ a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    charge γ a y ≤
      (32 / 2000^2 * drift γ a + hot a * drift γ a / 120000) * y -
        hot a * drift γ a / 10000 := by
  have hd : 0 ≤ drift γ a := drift_nonneg ha
  unfold charge hot
  by_cases ht : 1000 ≤ a
  · rw [if_pos ht]
    by_cases hsmall : y ≤ 12
    · rw [if_pos (And.intro ht hsmall)]
      linarith only [mul_nonneg hd hy]
    · have hnot : ¬ (1000 ≤ a ∧ y ≤ 12) := fun h => hsmall h.2
      rw [if_neg hnot]
      have hlarge : 0 ≤ y - 12 := by linarith
      linarith only [mul_nonneg hd hlarge]
  · simp [ht]

private lemma sum_const_idx (n : ℕ) (a : ℝ) :
    (∑ _i : Idx n, a) = Count n * a := by
  simp [Idx, Count, Finset.sum_const, nsmul_eq_mul]

private lemma charge_row_bound {N γ a : ℝ} (hN : 4 ≤ N)
    (hγ : γ ∈ Icc (-2 : ℝ) 0) (ha : 0 ≤ a) :
    (32 / 2000^2 * drift γ a + hot a * drift γ a / 120000) * (3 * N) -
      N * (hot a * drift γ a / 10000) ≤
        (N - 1) - (N - 1) / 20000 * (hot a * drift γ a) := by
  have hN0 : 0 ≤ N := by linarith
  unfold hot
  by_cases ht : 1000 ≤ a
  · rw [if_pos ht]
    have hd : 0 ≤ drift γ a := drift_nonneg ha
    linarith only [hN, hd, mul_nonneg hN0 hd]
  · rw [if_neg ht]
    have hd := drift_cold hγ ha (lt_of_not_ge ht)
    linarith only [hN, mul_le_mul_of_nonneg_right hd hN0]

private lemma charge_row {n : ℕ} (hN : 4 ≤ Count n)
    {γ : ℝ} (hγ : γ ∈ Icc (-2 : ℝ) 0)
    (x : Idx n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (he : (∑ i, x i) = 3 * Count n) (a : ℝ) (ha : 0 ≤ a) :
    (∑ j, charge γ a (x j)) ≤
      (Count n - 1) - (Count n - 1) / 20000 * (hot a * drift γ a) := by
  calc
    _ ≤ ∑ j, ((32 / 2000^2 * drift γ a + hot a * drift γ a / 120000) * x j -
          hot a * drift γ a / 10000) := by
      exact Finset.sum_le_sum fun j _ => charge_linear ha (hx j)
    _ ≤ (Count n - 1) - (Count n - 1) / 20000 * (hot a * drift γ a) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he, sum_const_idx]
      exact charge_row_bound hN hγ ha

theorem charge_sum {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : γ ∈ Icc (-2:ℝ) 0)
    (x : Idx n → ℝ) (hx : ∀ i, 0 ≤ x i) (he : (∑ i, x i) = 3*Count n) :
    (∑ i, ∑ j, charge γ (x i) (x j)) / (Count n * (Count n-1)) ≤
      1 - (1/(20000*Count n)) * ∑ i, hot (x i) * drift γ (x i) := by
  have hN : 4 ≤ Count n := by
    unfold Count
    exact_mod_cast (show 4 ≤ n + 2 by omega)
  have hpos : 0 < Count n := by linarith
  have hsub : 0 < Count n - 1 := by linarith
  have hs :
      (∑ i, ∑ j, charge γ (x i) (x j)) ≤
        ∑ i, ((Count n - 1) -
          (Count n - 1) / 20000 * (hot (x i) * drift γ (x i))) := by
    exact Finset.sum_le_sum fun i _ => charge_row hN hγ x hx he (x i) (hx i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_idx] at hs
  apply (div_le_iff₀ (mul_pos hpos hsub)).2
  refine hs.trans_eq ?_
  field_simp <;> ring

end KacRelaxation.Soft
