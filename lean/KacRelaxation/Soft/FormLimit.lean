-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Soft.Arc

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem pass_to_form (u : X → ℝ) {B J : ℝ≥0∞} (hb : B ≠ ∞) (hp : B ≠ 0)
    (h : ∀ v : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) v →
      J ≤ 6 * squareError u v + B * angularForm 0 1 1 v) :
    J ≤ B * closedForm 0 1 1 u := by
  have hδ : ∀ δ : ℝ, 0 < δ →
      J ≤ 6 * ENNReal.ofReal δ + B * closedForm 0 1 1 u := by
    intro δ hd
    have hlower : B⁻¹ * (J - 6 * ENNReal.ofReal δ) ≤ closedForm 0 1 1 u := by
      unfold closedForm
      refine le_iSup_of_le δ (le_iSup_of_le hd ?_)
      refine le_iInf fun v => le_iInf fun hv => le_iInf fun herr => ?_
      have hJ : J - 6 * ENNReal.ofReal δ ≤ B * angularForm 0 1 1 v := by
        apply tsub_le_iff_left.mpr
        exact (h v hv).trans
          (add_le_add (mul_le_mul_of_nonneg_left herr.le (by positivity)) le_rfl)
      calc
        B⁻¹ * (J - 6 * ENNReal.ofReal δ)
            ≤ B⁻¹ * (B * angularForm 0 1 1 v) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = angularForm 0 1 1 v := by
          rw [← mul_assoc, mul_comm B⁻¹ B, ENNReal.mul_inv_cancel hp hb, one_mul]
    apply tsub_le_iff_left.mp
    calc
      J - 6 * ENNReal.ofReal δ
          = B * (B⁻¹ * (J - 6 * ENNReal.ofReal δ)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hp hb, one_mul]
      _ ≤ B * closedForm 0 1 1 u :=
        mul_le_mul_of_nonneg_left hlower (by positivity)
  have hmul : Continuous (fun δ : ℝ => 6 * δ) :=
    continuous_const.mul continuous_id
  have hc : Continuous (fun δ : ℝ =>
      ENNReal.ofReal (6 * δ) + B * closedForm 0 1 1 u) :=
    (ENNReal.continuous_ofReal.comp hmul).add continuous_const
  have hlim : Tendsto (fun δ : ℝ =>
      ENNReal.ofReal (6 * δ) + B * closedForm 0 1 1 u)
      (𝓝[>] 0) (𝓝 (B * closedForm 0 1 1 u)) := by
    simpa using (hc.tendsto (0 : ℝ)).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    show ENNReal.ofReal 6 = 6 by norm_num]
  exact hδ δ hd

end KacRelaxation.Soft
