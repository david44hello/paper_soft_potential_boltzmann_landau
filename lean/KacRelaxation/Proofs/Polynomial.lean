-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem power_time_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ → ℝ) (a : ℝ), 0 < a →
      (∀ t, 0 ≤ t → 0 ≤ h t) →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → h t + (t - s) * a * h t ^ (1 + δ) ≤ h s) →
      ∀ t : ℝ, 0 < t → h t ≤ C * a ^ (-(1 / δ)) * t ^ (-(1 / δ)) := by
  have hδinv : δ * (1 / δ) = 1 := by
    rw [one_div, mul_inv_cancel₀ hδ.ne']
  let k : ℝ := (2 : ℝ) ^ (1 / δ)
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hkδ : k ^ δ = 2 := by
    unfold k
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (1 / δ) δ, hδinv, Real.rpow_one]
  let B : ℝ := 2 * k
  have hB : 0 < B := mul_pos (by norm_num) hk
  refine ⟨B ^ (1 / δ), Real.rpow_pos_of_pos hB _, ?_⟩
  intro h a ha hnon hineq
  have halve_bad : ∀ s : ℝ, 0 < s → B < s * a * h s ^ δ →
      B < s / 2 * a * h (s / 2) ^ δ := by
    intro s hs hbad
    have hs2 : 0 < s / 2 := half_pos hs
    have hhs : 0 < h s := by
      by_contra! hle
      have he : h s = 0 := le_antisymm hle (hnon s hs.le)
      rw [he, Real.zero_rpow hδ.ne', mul_zero] at hbad
      exact (not_lt_of_ge hB.le) hbad
    have hstep := hineq (s / 2) s hs2.le (by linarith)
    rw [Real.rpow_add hhs, Real.rpow_one] at hstep
    have hlow : k * h s ≤ h (s / 2) := by
      calc
        k * h s ≤ (s * a * h s ^ δ / 2) * h s := by
          apply mul_le_mul_of_nonneg_right _ hhs.le
          change 2 * k < s * a * h s ^ δ at hbad
          linarith only [hbad]
        _ = (s - s / 2) * a * (h s * h s ^ δ) := by ring
        _ ≤ h s + (s - s / 2) * a * (h s * h s ^ δ) :=
          le_add_of_nonneg_left hhs.le
        _ ≤ h (s / 2) := hstep
    calc
      B < s * a * h s ^ δ := hbad
      _ = s / 2 * a * (k * h s) ^ δ := by
        rw [Real.mul_rpow hk.le hhs.le, hkδ]
        ring
      _ ≤ s / 2 * a * h (s / 2) ^ δ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hk.le hhs.le) hlow hδ.le)
          (mul_pos hs2 ha).le
  have large : ∀ n : ℕ, ∀ s : ℝ, 0 < s → B < s * a * h s ^ δ →
      ((n : ℝ) + 1) * B < s * a * h 0 ^ δ := by
    intro n
    induction n with
    | zero =>
      intro s hs hbad
      have hle : h s ≤ h 0 := by
        have hstep := hineq 0 s le_rfl hs.le
        have hterm : 0 ≤ (s - 0) * a * h s ^ (1 + δ) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) ha.le)
            (Real.rpow_nonneg (hnon s hs.le) _)
        exact le_trans (le_add_of_nonneg_right hterm) hstep
      simp only [Nat.cast_zero, zero_add, one_mul]
      exact lt_of_lt_of_le hbad
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hnon s hs.le) hle hδ.le)
          (mul_pos hs ha).le)
    | succ n ih =>
      intro s hs hbad
      have hi := ih (s / 2) (half_pos hs) (halve_bad s hs hbad)
      have hn : 0 ≤ (n : ℝ) * B :=
        mul_nonneg (Nat.cast_nonneg n) hB.le
      rw [Nat.cast_succ]
      linarith only [hi, hn]
  intro t ht
  have hbound : t * a * h t ^ δ ≤ B := by
    by_contra! hbad
    obtain ⟨n, hn⟩ := exists_nat_gt (t * a * h 0 ^ δ / B)
    have hn' := (div_lt_iff₀ hB).mp hn
    have hn'' := large n t ht hbad
    linarith only [hB, hn', hn'']
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (mul_pos ht ha).le (Real.rpow_nonneg (hnon t ht.le) δ))
    hbound (one_div_pos.mpr hδ).le
  rw [Real.mul_rpow (mul_pos ht ha).le (Real.rpow_nonneg (hnon t ht.le) δ),
    Real.mul_rpow ht.le ha.le, ← Real.rpow_mul (hnon t ht.le),
    hδinv, Real.rpow_one] at hpow
  rw [Real.rpow_neg ha.le, Real.rpow_neg ht.le,
    ← div_eq_mul_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht (1 / δ))).2
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ha (1 / δ))).2
  calc
    h t * t ^ (1 / δ) * a ^ (1 / δ) =
        t ^ (1 / δ) * a ^ (1 / δ) * h t := by ring
    _ ≤ B ^ (1 / δ) := hpow

end KacRelaxation
