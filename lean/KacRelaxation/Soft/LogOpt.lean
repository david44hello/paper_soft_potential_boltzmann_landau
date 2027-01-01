-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The small-set exponent of the underlying weight is β/2. Constants
outside the optimized logarithm must be independent of β and a. -/
theorem log_optimize {C p : ℝ} (hc : 1 ≤ C) (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ a β A : ℝ, 0 < a → 0 < β → 0 < A →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ h m W D : ℝ, 0 < h → 0 < m → m ≤ h → m ≤ W → 0 ≤ D →
      (∀ L : ℝ, 48 ≤ L → A * exp (-(a/2) * (L/18)^(β/2)) * W ≤ m / (4*C) →
        h ≤ C * L^p * D + C * (A * exp (-(a/2) * (L/18)^(β/2)) * W)) →
      c * h / (1 + 2/a * log (K * W / m))^(2*p/β) ≤ D := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  refine ⟨1 / (2 * C * (48 : ℝ)^p), by positivity, ?_⟩
  intro a β A ha hβ hA
  let K : ℝ := max 1 (4 * C * A)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKA : 4 * C * A ≤ K := le_max_right _ _
  refine ⟨K, hK, ?_⟩
  intro h m W D hh hm hmh hmW hD hbound
  have hW : 0 < W := hm.trans_le hmW
  have hx : 1 ≤ K * W / m := by
    apply (le_div_iff₀ hm).2
    calc
      1 * m ≤ 1 * W := mul_le_mul_of_nonneg_left hmW zero_le_one
      _ ≤ K * W := mul_le_mul_of_nonneg_right hK hW.le
  let z : ℝ := 2 / a * log (K * W / m)
  have hz : 0 ≤ z := mul_nonneg (by positivity) (Real.log_nonneg hx)
  have hb : 1 ≤ 1 + z := le_add_of_nonneg_right hz
  have hbpos : 0 < 1 + z := zero_lt_one.trans_le hb
  have ht : 1 ≤ (1 + z)^(2/β) := Real.one_le_rpow hb (by positivity)
  have ht0 : 0 ≤ (1 + z)^(2/β) := zero_le_one.trans ht
  let L : ℝ := 48 * (1 + z)^(2/β)
  have hL : 48 ≤ L := by
    dsimp only [L]
    linarith only [ht]
  have hscale : (1 + z)^(2/β) ≤ L / 18 := by
    dsimp only [L]
    linarith only [ht]
  have hpow : z ≤ (L/18)^(β/2) := by
    calc
      z ≤ 1 + z := le_add_of_nonneg_left zero_le_one
      _ = ((1 + z)^(2/β))^(β/2) := by
        rw [← Real.rpow_mul hbpos.le,
          show (2 : ℝ) / β * (β / 2) = 1 by field_simp,
          Real.rpow_one]
      _ ≤ (L/18)^(β/2) := Real.rpow_le_rpow ht0 hscale (by positivity)
  have hcancel : a / 2 * z = log (K * W / m) := by
    dsimp only [z]
    rw [← mul_assoc, show a / 2 * (2 / a) = 1 by field_simp, one_mul]
  have hexp : -(a/2) * (L/18)^(β/2) ≤ -log (K * W / m) := by
    rw [neg_mul]
    apply neg_le_neg
    exact hcancel.ge.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have htail : A * exp (-(a/2) * (L/18)^(β/2)) * W ≤ m / (4*C) := by
    calc
      A * exp (-(a/2) * (L/18)^(β/2)) * W
          ≤ A * exp (-log (K * W / m)) * W :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA.le) hW.le
      _ = A * m / K := by
        rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hx)]
        field_simp <;> ring
      _ ≤ m / (4 * C) := by
        apply (div_le_div_iff₀ hKpos (by positivity : 0 < 4 * C)).2
        calc
          A * m * (4 * C) = m * (4 * C * A) := by ring
          _ ≤ m * K := mul_le_mul_of_nonneg_left hKA hm.le
  have hmain := hbound L hL htail
  have hsmall := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp htail
  have hhalf : h ≤ 2 * (C * L^p * D) := by
    linear_combination 2 * hmain + hsmall / 2 + hmh / 2 + hh.le / 2
  have hLp : L^p = (48 : ℝ)^p * (1 + z)^(2*p/β) := by
    dsimp only [L]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 48) ht0,
      ← Real.rpow_mul hbpos.le,
      show (2 : ℝ) / β * p = 2 * p / β by ring]
  rw [hLp] at hhalf
  change (1 / (2 * C * (48 : ℝ)^p)) * h / (1 + z)^(2*p/β) ≤ D
  apply (div_le_iff₀ (by positivity : 0 < (1 + z)^(2*p/β))).2
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (by positivity : 0 < 2 * C * (48 : ℝ)^p)).2
  calc
    h ≤ 2 * (C * ((48 : ℝ)^p * (1 + z)^(2*p/β)) * D) := hhalf
    _ = D * (1 + z)^(2*p/β) * (2 * C * (48 : ℝ)^p) := by ring

end KacRelaxation.Soft
