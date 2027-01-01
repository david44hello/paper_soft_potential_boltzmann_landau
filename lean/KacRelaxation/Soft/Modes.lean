-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

open intervalIntegral in
private lemma integral_linear_mode (a c : ℝ) :
    (∫ t in a..(1 : ℝ), c * (1 - t)) = c * ((1 - a)^2 / 2) := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a 1 :=
    continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => t) volume a 1 :=
    continuous_id.intervalIntegrable _ _
  have hid : (∫ t in a..(1 : ℝ), t) = (1 - a^2) / 2 := by
    calc
      _ = ∫ t in a..(1 : ℝ), t ^ (1 : ℕ) := by simp only [pow_one]
      _ = _ := by
        rw [integral_pow]
        norm_num
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const, smul_eq_mul, hid]
  ring

private lemma mode_width_bound (r : ℝ) :
    1 - cos r ≤ r^2 / 2 := by
  have he : cos r = 1 - 2 * sin (r / 2)^2 := by
    have h := Real.cos_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h
    linarith only [h, Real.sin_sq_add_cos_sq (r / 2)]
  have hs : sin (r / 2)^2 ≤ r^2 / 4 := by
    calc
      _ = |sin (r / 2)|^2 := (sq_abs _).symm
      _ ≤ |r / 2|^2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (show |sin (r / 2)| ≤ |r / 2| from Real.abs_sin_le_abs) 2
      _ = _ := by
        rw [sq_abs]
        ring
  linarith only [he, hs]

private lemma mode_width_sq_bound (r : ℝ) :
    (1 - cos r)^2 / 2 ≤ r^4 := by
  have hw := mode_width_bound r
  have hn : 0 ≤ 1 - cos r := sub_nonneg.mpr (Real.cos_le_one r)
  calc
    _ ≤ (r^2 / 2)^2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hw 2) (by norm_num)
    _ = r^4 / 8 := by ring
    _ ≤ r^4 := by linarith only [show 0 ≤ r^4 by positivity]

theorem mode_bounds (hmark : LegendreMarkov)
    (hl : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 → leg (k+1) t ≤ 1 - (1 - t)/4)
    (hc : ∀ k, Continuous (leg k)) (k : ℕ) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    (1 - cos r)^2/8 ≤ capMode (k+1) r ∧
      capMode (k+1) r ≤ r^4 * ((k:ℝ)+1)*(k+2) := by
  have hr₂ : r^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hr.le hu 2
  have hcos : 0 ≤ cos r := by
    linarith only [mode_width_bound r, hr₂]
  have hab : cos r ≤ 1 := Real.cos_le_one r
  have hi : IntervalIntegrable (fun t => 1 - leg (k+1) t) volume (cos r) 1 :=
    (continuous_const.sub (hc (k+1))).intervalIntegrable _ _
  have hlin : ∀ c : ℝ,
      IntervalIntegrable (fun t => c * (1 - t)) volume (cos r) 1 := by
    intro c
    exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  unfold capMode
  constructor
  · calc
      _ = ∫ t in cos r..(1 : ℝ), (1 / 4 : ℝ) * (1 - t) := by
        rw [integral_linear_mode]
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hab (hlin (1 / 4)) hi ?_
        intro t ht
        have hp := hl k t ⟨hcos.trans ht.1, ht.2⟩
        linarith only [hp]
  · calc
      _ ≤ ∫ t in cos r..(1 : ℝ), ((k : ℝ) + 1)^2 * (1 - t) := by
        refine intervalIntegral.integral_mono_on hab hi (hlin (((k : ℝ) + 1)^2)) ?_
        intro t ht
        have hm := hmark (k+1) t ⟨(Real.neg_one_le_cos r).trans ht.1, ht.2⟩
        push_cast at hm
        linarith only [(abs_le.mp hm).1]
      _ = ((k : ℝ) + 1)^2 * ((1 - cos r)^2 / 2) :=
        integral_linear_mode _ _
      _ ≤ ((k : ℝ) + 1)^2 * r^4 :=
        mul_le_mul_of_nonneg_left (mode_width_sq_bound r) (sq_nonneg _)
      _ = r^4 * ((k : ℝ) + 1) * ((k : ℝ) + 1) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (show (k : ℝ) + 1 ≤ (k : ℝ) + 2 by linarith) (by positivity)

theorem chord_bounds (hs : SphereModes)
    (hb : ∀ (k : ℕ) (r : ℝ), 0 < r → r ≤ 1 →
      (1 - cos r)^2/8 ≤ capMode (k+1) r ∧
        capMode (k+1) r ≤ r^4 * ((k:ℝ)+1)*(k+2))
    (f : V → ℝ) (hf : Measurable f) (hi : Integrable (fun a => f a ^ 2) angular)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ENNReal.ofReal ((1 - cos r)^2/16) * freeChord f ≤ chord f r ∧
    (ContDiff ℝ (⊤ : ℕ∞) f → chord f r ≤ ENNReal.ofReal (r^4) * surfaceD f) := by
  obtain ⟨m, hfree, hchord, hsurf⟩ := hs f hf hi
  rw [hfree, hchord r hr hu]
  constructor
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    have h := (hb k r hr hu).1
    rw [show (1 - cos r)^2 / 8 = (1 - cos r)^2 / 16 * 2 by ring] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by positivity),
      show ENNReal.ofReal 2 = 2 by norm_num] at he
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he bot_le
  · intro hd
    rw [hsurf hd, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    have h := (hb k r hr hu).2
    rw [mul_assoc] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (show 0 ≤ r^4 by positivity)] at he
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he bot_le

end KacRelaxation.Soft
