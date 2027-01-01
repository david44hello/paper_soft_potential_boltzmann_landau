-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

theorem weight_lower {γ e r : ℝ} (hγ : γ ≤ 0) (he : 0 < e) (hr : 0 ≤ r)
    (h : r^2 ≤ 2*e) :
    1 ≤ ENNReal.ofReal ((2*e)^(|γ|/2)) * weight γ r := by
  have hn : 0 ≤ -γ := neg_nonneg.mpr hγ
  have hp : r ^ (-γ) ≤ (2*e)^(|γ|/2) := by
    rw [abs_of_nonpos hγ]
    calc
      r ^ (-γ) = (r ^ 2) ^ (-γ / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hr]
        rw [show (2 : ℝ) * (-γ / 2) = -γ by ring]
      _ ≤ (2 * e) ^ (-γ / 2) :=
        Real.rpow_le_rpow (sq_nonneg r) h (div_nonneg hn (by norm_num))
  have hb := ENNReal.ofReal_le_ofReal hp
  rw [← ENNReal.ofReal_rpow_of_nonneg hr hn, ENNReal.rpow_neg] at hb
  have hi := ENNReal.inv_le_inv.mpr hb
  rw [inv_inv] at hi
  have hc : 0 < ENNReal.ofReal ((2*e)^(|γ|/2)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  unfold weight
  calc
    1 = ENNReal.ofReal ((2*e)^(|γ|/2)) *
        (ENNReal.ofReal ((2*e)^(|γ|/2)))⁻¹ :=
      (ENNReal.mul_inv_cancel hc.ne' ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi bot_le

private lemma lintegral_le_scaled_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ ∞)
    {f g : α → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x ≤ c * g x) :
    (∫⁻ x, f x ∂μ) ≤ c * ∫⁻ x, g x ∂μ := by
  rw [← lintegral_const_mul']
  · exact lintegral_mono_ae h
  · exact hc

private lemma jumpPair_scaled {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (b : Profile) (G : Gas 1 → ℝ) (i j : Idx 1) (hij : i ≠ j)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    jumpPair b 0 1 G i j ≤
      ENNReal.ofReal ((2*e)^(|γ|/2)) * jumpPair b γ (√(e/9)) G i j := by
  unfold jumpPair
  apply lintegral_le_scaled_of_ae ENNReal.ofReal_ne_top
  filter_upwards [distance] with x hx
  have hw := weight_lower hγ he
    (show 0 ≤ √(e/9) * ‖x i - x j‖ by positivity) (hx i j hij)
  apply lintegral_le_scaled_of_ae ENNReal.ofReal_ne_top
  refine Filter.Eventually.of_forall fun ω => ?_
  have hz (t : ℝ) : weight 0 t = 1 := by
    simp [weight]
  rw [hz, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw bot_le) bot_le

theorem jump_scaled {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 < e)
    (b : Profile) (G : Gas 1 → ℝ)
    (distance : ∀ᵐ x ∂πN 1, ∀ i j, i ≠ j → (√(e/9) * ‖x i - x j‖)^2 ≤ 2 * e) :
    raw (.jump b) 0 1 G ≤ ENNReal.ofReal ((2*e)^(|γ|/2)) * raw (.jump b) γ (√(e/9)) G := by
  have hdiv (a : ℝ≥0∞) : a / 2 = a * (2 : ℝ≥0∞)⁻¹ :=
    div_eq_mul_inv _ _
  simp only [raw, hdiv, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact jumpPair_scaled hγ he b G i j (ne_of_lt (Finset.mem_Ioi.mp hj)) distance

end KacRelaxation.Soft
