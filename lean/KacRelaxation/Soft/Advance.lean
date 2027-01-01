-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

/-- In a chain, y i is the square mass tested against the probability
of reaching the set after i steps. Insert t=exp(-b*s/(ν+2)) at each step. -/
theorem word_decay {A B ν β : ℝ} (ha : 0 < A) (hb : 0 < B) (hn : 0 < ν) (hβ : 0 < β)
    (l : ℕ) : ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (s D M : ℝ), 0 ≤ s → 0 ≤ D → 0 ≤ M →
    ∀ y : ℕ → ℝ, y l ≤ B * M * exp (-β * s) →
    (∀ i, i < l → ∀ t : ℝ, 0 < t → t ≤ 1 →
      y i ≤ A * t^ν * D + A * t^(-2:ℝ) * y (i+1)) →
    y 0 ≤ C * (D + M) * exp (-b * s) := by
  induction l with
  | zero =>
    refine ⟨B, β, hb, hβ, ?_⟩
    intro s D M hs hD hM y hy hstep
    exact hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hb.le)
      (Real.exp_pos _).le)
  | succ l ih =>
    obtain ⟨C, b, hC, hbp, hih⟩ := ih
    refine ⟨A + A * C, b * ν / (ν + 2), by positivity, by positivity, ?_⟩
    intro s D M hs hD hM y hy hstep
    have h1 : y 1 ≤ C * (D + M) * exp (-b * s) := by
      apply hih s D M hs hD hM (fun i => y (i + 1)) hy
      intro i hi t ht ht1
      exact hstep (i + 1) (Nat.succ_lt_succ hi) t ht ht1
    let x : ℝ := -b * s / (ν + 2)
    have hd : 0 < ν + 2 := by positivity
    have hx : x ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbp.le) hs) hd.le
    have ht : exp x ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
    have he : x * (-2 : ℝ) + -b * s = x * ν := by
      dsimp [x]
      field_simp [hd.ne'] <;> ring
    have hf : x * ν = -(b * ν / (ν + 2)) * s := by
      dsimp [x]
      ring
    calc
      y 0 ≤ A * (exp x)^ν * D + A * (exp x)^(-2 : ℝ) * y 1 :=
        hstep 0 (Nat.zero_lt_succ l) (exp x) (Real.exp_pos x) ht
      _ ≤ A * (exp x)^ν * (D + M) +
          A * (exp x)^(-2 : ℝ) * (C * (D + M) * exp (-b * s)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = A * (D + M) * exp (x * ν) +
          A * C * (D + M) * (exp (x * (-2 : ℝ)) * exp (-b * s)) := by
        rw [← Real.exp_mul, ← Real.exp_mul]
        ring
      _ = (A + A * C) * (D + M) * exp (-(b * ν / (ν + 2)) * s) := by
        rw [← Real.exp_add, he, hf]
        ring

end KacRelaxation.Soft
