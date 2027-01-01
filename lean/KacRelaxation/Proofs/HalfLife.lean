-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem entropy_halving_decay {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ)
    (hn : 0 ≤ h 0)
    (hm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → h t ≤ h s)
    (half : ∀ s : ℝ, 0 ≤ s → h (s + T) ≤ h s / 2) :
    ∀ t : ℝ, 0 ≤ t → h t ≤ 2 * exp (-(log 2 / T) * t) * h 0 := by
  have hstep : ∀ n : ℕ, h ((n : ℝ) * T) ≤ exp (-(log 2) * (n : ℝ)) * h 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      calc
        h ((n : ℝ) * T + T) ≤ h ((n : ℝ) * T) / 2 :=
          half _ (by positivity)
        _ ≤ exp (-(log 2) * (n : ℝ)) * h 0 / 2 := by
          linarith only [ih]
        _ = exp (-(log 2) * ((n : ℝ) + 1)) * h 0 := by
          rw [mul_add, mul_one, Real.exp_add, Real.exp_neg (log 2),
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          ring
  intro t ht
  let n : ℕ := ⌊t / T⌋₊
  have hlow : (n : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hu : t / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have he : -(log 2) * (n : ℝ) ≤ log 2 + -(log 2 / T) * t := by
    rw [show -(log 2 / T) * t = -(log 2) * (t / T) by ring]
    linarith only [mul_lt_mul_of_pos_left hu hlog]
  calc
    h t ≤ h ((n : ℝ) * T) := hm _ _ (by positivity) hlow
    _ ≤ exp (-(log 2) * (n : ℝ)) * h 0 := hstep n
    _ ≤ exp (log 2 + -(log 2 / T) * t) * h 0 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hn
    _ = 2 * exp (-(log 2 / T) * t) * h 0 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end KacRelaxation
