-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma sq_rpow_eq (y : ℝ) (hy : 0 ≤ y) (t : ℝ) :
    (y ^ 2) ^ t = y ^ (2 * t) := by
  rw [Real.rpow_mul hy, Real.rpow_two]

theorem high_power (k L : ℝ) (hk : 1 < k) (hL : 0 < L) (x : V) :
    high L x ≤ L^(-(k-1)) * power k x := by
  unfold high power
  split_ifs with h
  · have hx : 0 < ‖x‖ ^ 2 := hL.trans h
    have hp : 0 < L ^ (k - 1) := Real.rpow_pos_of_pos hL _
    have hm : L ^ (k - 1) ≤ (‖x‖ ^ 2) ^ (k - 1) :=
      Real.rpow_le_rpow hL.le h.le (sub_nonneg.mpr hk.le)
    rw [← sq_rpow_eq ‖x‖ (norm_nonneg x) k, Real.rpow_neg hL.le]
    calc
      ‖x‖ ^ 2 = (L ^ (k - 1))⁻¹ * (L ^ (k - 1) * ‖x‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ (L ^ (k - 1))⁻¹ * ((‖x‖ ^ 2) ^ (k - 1) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hm hx.le) (inv_nonneg.mpr hp.le)
      _ = (L ^ (k - 1))⁻¹ * (‖x‖ ^ 2) ^ (k - 1 + 1) := by
        rw [Real.rpow_add hx, Real.rpow_one]
      _ = (L ^ (k - 1))⁻¹ * (‖x‖ ^ 2) ^ k := by
        rw [sub_add_cancel]
  · positivity

private lemma sq_le_exp (β a y : ℝ) (hb : 0 < β) (ha : 0 < a)
    (hy : 0 ≤ y) :
    y ^ 2 ≤ expFactor β a * exp (a / 2 * y ^ β) := by
  have hlin : a * β / 4 * y ^ β ≤ exp (a * β / 4 * y ^ β - 1) := by
    linarith only [Real.add_one_le_exp (a * β / 4 * y ^ β - 1)]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at hlin
  have hbase : y ^ β ≤
      4 / (a * β * exp 1) * exp (a * β / 4 * y ^ β) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < a * β * exp 1 by positivity)]
    linarith only [hlin]
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hy β) hbase
    (show 0 ≤ 2 / β by positivity)
  have hβ : β * (2 / β) = 2 := by
    rw [mul_comm, div_mul_cancel₀ _ hb.ne']
  have he : a * β / 4 * y ^ β * (2 / β) = a / 2 * y ^ β := by
    calc
      a * β / 4 * y ^ β * (2 / β) =
          a / 4 * y ^ β * (β * (2 / β)) := by ring
      _ = a / 2 * y ^ β := by
        rw [hβ]
        ring
  rw [← Real.rpow_mul hy, hβ, Real.rpow_two,
      Real.mul_rpow (show 0 ≤ 4 / (a * β * exp 1) by positivity)
        (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, he] at hp
  unfold expFactor
  exact hp

theorem high_exp (β a L : ℝ) (hb : 0 < β) (ha : 0 < a) (hL : 0 < L) (x : V) :
    high L x ≤ expFactor β a * exp (-(a/2) * L^(β/2)) * expo β a x := by
  have hf : 0 ≤ expFactor β a := by
    unfold expFactor
    positivity
  unfold high expo
  split_ifs with h
  · have ht : L ^ (β / 2) ≤ ‖x‖ ^ β := by
      calc
        L ^ (β / 2) ≤ (‖x‖ ^ 2) ^ (β / 2) :=
          Real.rpow_le_rpow hL.le h.le (by positivity)
        _ = ‖x‖ ^ β := by
          rw [sq_rpow_eq ‖x‖ (norm_nonneg x),
            show (2 : ℝ) * (β / 2) = β by ring]
    rw [mul_assoc, ← Real.exp_add]
    refine (sq_le_exp β a ‖x‖ hb ha (norm_nonneg x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hf
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left ht ha.le]
  · exact mul_nonneg (mul_nonneg hf (Real.exp_pos _).le) (Real.exp_pos _).le

end KacRelaxation.Soft
