-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- The threshold m is h for a linear moment cost or min(1,h) for the
nonlinear estimate, with q=k-1. -/
theorem poly_optimize {C p q : ℝ} (hc : 1 ≤ C) (hp : 0 < p) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ h m W D : ℝ, 0 < h → 0 < m → m ≤ h → m ≤ W → 0 ≤ D →
      (∀ L : ℝ, 48 ≤ L → (18 / L)^q * W ≤ m / (4*C) →
        h ≤ C * L^p * D + C * ((18 / L)^q * W)) →
      c * h * m^(p/q) / W^(p/q) ≤ D := by
  have hC : 0 < C := by linarith
  let c : ℝ := 1 / (2 * C * (48 : ℝ)^p * (4*C)^(p/q))
  have hcpos : 0 < c := by
    unfold c
    positivity
  refine ⟨c, hcpos, ?_⟩
  intro h m W D hh hm hmh hmW hD H
  have hW : 0 < W := lt_of_lt_of_le hm hmW
  let A : ℝ := 4 * C * W / m
  have hA : 1 ≤ A := by
    unfold A
    apply (le_div_iff₀ hm).2
    rw [one_mul]
    exact hmW.trans (le_mul_of_one_le_left hW.le (by linarith only [hc]))
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hroot : 1 ≤ A ^ (1 / q) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / q) := (Real.one_rpow _).symm
      _ ≤ A ^ (1 / q) := Real.rpow_le_rpow (by norm_num) hA (by positivity)
  have hrootpos : 0 < A ^ (1 / q) := lt_of_lt_of_le zero_lt_one hroot
  let L : ℝ := 48 * A ^ (1 / q)
  have hL : 48 ≤ L := by
    unfold L
    linarith only [hroot]
  have hLpos : 0 < L := by linarith only [hL]
  have hratio : 18 / L ≤ 1 / (A ^ (1 / q)) := by
    apply (div_le_div_iff₀ hLpos hrootpos).2
    unfold L
    linarith only [hrootpos]
  have hdecay : (18 / L)^q ≤ 1 / A := by
    calc
      (18 / L)^q ≤ (1 / (A ^ (1 / q)))^q :=
        Real.rpow_le_rpow (by positivity) hratio hq.le
      _ = 1 / A := by
        have hcancel : (1 / q) * q = 1 := by
          rw [one_div, inv_mul_cancel₀ hq.ne']
        rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hrootpos.le,
          Real.one_rpow, ← Real.rpow_mul hApos.le, hcancel, Real.rpow_one]
  have hcost : (18 / L)^q * W ≤ m / (4*C) := by
    calc
      (18 / L)^q * W ≤ (1 / A) * W :=
        mul_le_mul_of_nonneg_right hdecay hW.le
      _ = m / (4*C) := by
        unfold A
        field_simp <;> ring
  have hbound := H L hL hcost
  have hsmall : C * ((18 / L)^q * W) ≤ m / 4 := by
    calc
      C * ((18 / L)^q * W) ≤ C * (m / (4*C)) :=
        mul_le_mul_of_nonneg_left hcost hC.le
      _ = m / 4 := by
        field_simp <;> ring
  have hlarge : h ≤ 2 * (C * L^p * D) := by
    linarith only [hbound, hsmall, hmh, hh]
  have hLpow :
      L^p = (48 : ℝ)^p * ((4*C)^(p/q) * W^(p/q) / m^(p/q)) := by
    have hexp : (1 / q) * p = p / q := by ring
    unfold L
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 48) hrootpos.le,
      ← Real.rpow_mul hApos.le, hexp]
    unfold A
    rw [Real.div_rpow (by positivity : 0 ≤ 4 * C * W) hm.le,
      Real.mul_rpow (by positivity : 0 ≤ 4 * C) hW.le]
  calc
    c * h * m^(p/q) / W^(p/q)
        ≤ c * (2 * (C * L^p * D)) * m^(p/q) / W^(p/q) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlarge hcpos.le) (by positivity))
        (by positivity)
    _ = D := by
      rw [hLpow]
      unfold c
      field_simp <;> ring

end KacRelaxation.Soft
