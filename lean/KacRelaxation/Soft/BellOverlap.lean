-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma overlap_sq_sub (x y : V) :
    ‖x - y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
  calc
    ‖x - y‖^2 ≤ (‖x‖ + ‖y‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    _ ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2 := by
      linarith only [sq_nonneg (‖x‖ - ‖y‖)]

private lemma overlap_distance (u w v : V) :
    ‖v - u‖^2 ≤ 2 * ‖v - w‖^2 + 4 * ‖w‖^2 + 4 * ‖u‖^2 := by
  have h₁ := overlap_sq_sub (v - w) (u - w)
  have he : v - w - (u - w) = v - u := by abel
  rw [he] at h₁
  have h₂ := overlap_sq_sub u w
  linarith only [h₁, h₂]

private lemma overlap_bell_log (a : V) {s : ℝ} (hs : 0 < s) (v : V) :
    log (bell a s v) =
      (-3/2 : ℝ) * (log (2 * π) + log s) - ‖v - a‖^2 / (2 * s) := by
  have hc : 0 < 2 * π := by positivity
  have hb : 0 < 2 * π * s := mul_pos hc hs
  unfold bell
  rw [Real.log_mul (Real.rpow_pos_of_pos hb _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hb, Real.log_mul hc.ne' hs.ne', Real.log_exp]
  ring

private lemma overlap_log_bells {u w : V} {t p : ℝ}
    (h : Balanced u w t p) (v : V) :
    log (bell w (narrow p) v) - log (bell u t v) ≤ 15 / p := by
  have ht : 0 < t := by linarith only [h.broad.1]
  have hn : 0 < narrow p := Real.exp_pos _
  have hlog : log (narrow p) = -2 / p := Real.log_exp _
  have h₁ : ‖v - u‖^2 / (2 * t) ≤ ‖v - u‖^2 := by
    apply (div_le_iff₀ (show 0 < 2 * t by positivity)).2
    have ht' : 0 ≤ 2 * t - 1 := by linarith only [h.broad.1]
    linarith only [mul_nonneg (sq_nonneg ‖v - u‖) ht']
  have h₂ : 2 * ‖v - w‖^2 ≤ ‖v - w‖^2 / (2 * narrow p) := by
    apply (le_div_iff₀ (show 0 < 2 * narrow p by positivity)).2
    have hn' : 0 ≤ 1 - 4 * narrow p := by linarith only [h.thin]
    linarith only [mul_nonneg (sq_nonneg ‖v - w‖) hn']
  have h₃ : 2 + 4 * ‖w‖^2 + 4 * ‖u‖^2 ≤ 12 / p := by
    apply (le_div_iff₀ h.pos).2
    have hu := mul_le_mul_of_nonneg_left h.close h.pos.le
    linarith only [h.cost, h.small, hu]
  have h₄ : log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  have hsplit : 15 / p = (-3/2 : ℝ) * (-2 / p) + 12 / p := by ring
  rw [overlap_bell_log w hn v, overlap_bell_log u ht v, hlog, hsplit]
  linarith only [h₁, h₂, h₃, h₄, h.broad.2, overlap_distance u w v]

private lemma overlap_log_mix {p a b : ℝ}
    (hp : 0 < p) (hs : p ≤ 1 / 100) (ha : 0 < a) (hb : 0 < b)
    (hab : log b - log a ≤ 15 / p) :
    0 ≤ log ((1-p)*a + p*b) - log ((1-p)*a) ∧
      log ((1-p)*a + p*b) - log ((1-p)*a) ≤ 20 / p := by
  have he : 0 < 1 - p := by linarith only [hs]
  have hbase : 0 < (1-p)*a := mul_pos he ha
  have hle : (1-p)*a ≤ (1-p)*a + p*b :=
    le_add_of_nonneg_right (mul_pos hp hb).le
  have hmix : 0 < (1-p)*a + p*b := hbase.trans_le hle
  refine ⟨sub_nonneg.mpr (Real.log_le_log hbase hle), ?_⟩
  have hl : -1 ≤ log (1 - p) := by
    have hi : (1 - p)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ he]
      linarith only [hs]
    have hi' := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
    rw [Real.log_inv] at hi'
    linarith only [hi, hi']
  have hbound : log ((1-p)*a + p*b) ≤ log a + 15 / p := by
    rcases le_total b a with hba | hab'
    · have hm : (1-p)*a + p*b ≤ a := by
        linarith only [mul_le_mul_of_nonneg_left hba hp.le]
      exact (Real.log_le_log hmix hm).trans
        (le_add_of_nonneg_right (by positivity))
    · have hm : (1-p)*a + p*b ≤ b := by
        linarith only [mul_le_mul_of_nonneg_left hab' he.le]
      linarith only [Real.log_le_log hmix hm, hab]
  have hpad : 1 ≤ 5 / p := by
    rw [le_div_iff₀ hp]
    linarith only [hs]
  have hsplit : 20 / p = 15 / p + 5 / p := by ring
  rw [Real.log_mul he.ne' ha.ne', hsplit]
  linarith only [hl, hbound, hpad]

theorem overlap_log {u w : V} {t p : ℝ} (h : Balanced u w t p) (v : V) :
    let f := bell u t
    let g := bell w (narrow p)
    let F := blend p f g
    0 ≤ log (F v) - log ((1-p)*f v) ∧
      log (F v) - log ((1-p)*f v) ≤ 20/p := by
  have ht : 0 < t := by linarith only [h.broad.1]
  have hn : 0 < narrow p := Real.exp_pos _
  exact overlap_log_mix h.pos h.small (bell_pos u ht v) (bell_pos w hn v)
    (overlap_log_bells h v)

end KacRelaxation.Soft
