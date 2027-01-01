-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Doublet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma mix_mul_log_lower {x : ℝ} (hx : 0 < x) :
    x - 1 ≤ x * log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hm
  linarith only [hm]

private lemma mix_mul_log_half {x : ℝ} (hx : 0 < x) :
    -(1/2 : ℝ) ≤ x * log x := by
  have h := mix_mul_log_lower (mul_pos (by norm_num : (0 : ℝ) < 2) hx)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne'] at h
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hx.le
  nlinarith only [h, h₂]

private lemma mix_broad_bounds {u w : V} {t p : ℝ} (h : Balanced u w t p) :
    0 ≤ bellH u t ∧ bellH u t ≤ 1 := by
  have ht : 0 < t := by linarith only [h.broad.1]
  have hlog : -(1/5 : ℝ) ≤ log t := by
    by_contra! hlt
    nlinarith only [h.broad.1, mix_mul_log_lower ht,
      mul_lt_mul_of_pos_left hlt ht]
  unfold bellH
  constructor
  · linarith only [sq_nonneg ‖u‖, Real.log_le_sub_one_of_pos ht]
  · linarith only [h.close, h.broad.2, hlog]

private lemma mix_narrow_bounds {u w : V} {t p : ℝ} (h : Balanced u w t p) :
    29/10 ≤ p * bellH w (narrow p) ∧ p * bellH w (narrow p) ≤ 31/10 := by
  have hp := h.pos
  have hlog : p * log (narrow p) = -2 := by
    rw [narrow, Real.log_exp, mul_comm, div_mul_cancel₀ _ hp.ne']
  have hn : 0 < narrow p := Real.exp_pos _
  have hn₀ := mul_nonneg hp.le hn.le
  have hn₁ := mul_le_mul_of_nonneg_left h.thin hp.le
  have hw₀ := mul_nonneg hp.le (sq_nonneg ‖w‖)
  have heq : p * bellH w (narrow p) =
      (p * ‖w‖^2 + 3 * (p * narrow p) - 3 * p -
        3 * (p * log (narrow p))) / 2 := by
    unfold bellH
    ring
  rw [hlog] at heq
  constructor
  · linarith only [heq, hw₀, hn₀, h.small]
  · nlinarith only [heq, h.cost, hn₁, hp, h.small]

theorem doublet_entropy_bounds {u w : V} {t p H : ℝ} (h : Balanced u w t p)
    (hlo : (1-p)*bellH u t + p*bellH w (narrow p) +
      (1-p)*log (1-p) + p*log p ≤ H)
    (hhi : H ≤ (1-p)*bellH u t + p*bellH w (narrow p)) :
    H ∈ Icc 2 5 := by
  have hp := h.pos
  have hq : 0 < 1 - p := by linarith only [h.small]
  obtain ⟨hb₀, hb₁⟩ := mix_broad_bounds h
  obtain ⟨hw₀, hw₁⟩ := mix_narrow_bounds h
  have hu₀ : 0 ≤ (1-p) * bellH u t := mul_nonneg hq.le hb₀
  have hu₁ : (1-p) * bellH u t ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hb₁ hq.le, hp]
  have hqlog := mix_mul_log_lower hq
  have hplog := mix_mul_log_half hp
  constructor
  · linarith only [hlo, hu₀, hw₀, hqlog, hplog, h.small]
  · linarith only [hhi, hu₁, hw₁]

end KacRelaxation.Soft
