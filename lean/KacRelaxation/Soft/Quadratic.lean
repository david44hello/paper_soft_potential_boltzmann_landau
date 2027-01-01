-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

private lemma integral_scale {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℝ) (f : α → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal a * f x ∂μ) = ENNReal.ofReal a * ∫⁻ x, f x ∂μ := by
  apply lintegral_const_mul'
  exact ENNReal.ofReal_ne_top

private lemma fderiv_scale (g : V → ℝ) (c : ℝ) (a : V) :
    fderiv ℝ (fun w => c * g w) a = c • fderiv ℝ g a := by
  by_cases hc : c = 0
  · subst c
    simp
  by_cases h : DifferentiableAt ℝ g a
  · exact (h.hasFDerivAt.const_smul c).fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun w => c * g w) a := by
      intro hd
      apply h
      have heq : (fun w => c⁻¹ * (c * g w)) = g := by
        funext w
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [← heq]
      exact hd.const_smul c⁻¹
    rw [fderiv_zero_of_not_differentiableAt h',
      fderiv_zero_of_not_differentiableAt h, smul_zero]

private lemma gradSq_scale (v : Gas n → ℝ) (c : ℝ) (i j : Idx n) (x : Gas n) :
    gradSq (fun y => c * v y) i j x = c ^ 2 * gradSq v i j x := by
  have hsmul (T : V →L[ℝ] ℝ) (w : V) : (c • T) w = c * T w := rfl
  simp only [gradSq, fderiv_scale, hsmul, mul_pow, Finset.mul_sum]

theorem angular_scale (v : Gas n → ℝ) (c γ s ε : ℝ) :
    angularForm γ s ε (fun x => c * v x) =
      ENNReal.ofReal (c^2) * angularForm γ s ε v := by
  unfold angularForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_scale]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gradSq_scale v c i j x, mul_left_comm _ (c ^ 2),
    ENNReal.ofReal_mul (sq_nonneg c)]

private lemma squareError_scale (u v : Gas n → ℝ) (c : ℝ) :
    squareError (fun x => c * u x) (fun x => c * v x) =
      ENNReal.ofReal (c ^ 2) * squareError u v := by
  unfold squareError
  rw [← integral_scale]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_sub, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]

private lemma scale_le_iff {a b : ℝ≥0∞} (hab : a * b = 1) (x y : ℝ≥0∞) :
    a * x ≤ y ↔ x ≤ b * y := by
  constructor
  · intro h
    calc
      x = b * (a * x) := by
        rw [← mul_assoc, mul_comm b a, hab, one_mul]
      _ ≤ b * y := by gcongr
  · intro h
    calc
      a * x ≤ a * (b * y) := by gcongr
      _ = y := by rw [← mul_assoc, hab, one_mul]

theorem closed_scale (u : Gas n → ℝ) {c : ℝ} (hc : 0 < c) (γ s ε : ℝ) :
    closedForm γ s ε (fun x => c * u x) ≤
      ENNReal.ofReal (c^2) * closedForm γ s ε u := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hinv : ENNReal.ofReal ((c ^ 2)⁻¹) * ENNReal.ofReal (c ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc2.le),
      inv_mul_cancel₀ hc2.ne', ENNReal.ofReal_one]
  unfold closedForm
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  rw [← scale_le_iff hinv]
  refine le_iSup_of_le ((c ^ 2)⁻¹ * δ) ?_
  refine le_iSup_of_le (mul_pos (inv_pos.mpr hc2) hδ) ?_
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun he => ?_
  have herr : squareError (fun x => c * u x) (fun x => c * v x) <
      ENNReal.ofReal δ := by
    rw [squareError_scale]
    apply lt_of_not_ge
    rw [← scale_le_iff hinv]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc2.le)] at he
    exact he.not_ge
  have hv' : ContDiff ℝ (⊤ : ℕ∞) (fun x => c * v x) :=
    contDiff_const.mul hv
  rw [scale_le_iff hinv, ← angular_scale]
  refine iInf_le_of_le (fun x => c * v x) ?_
  refine iInf_le_of_le hv' ?_
  exact iInf_le_of_le herr le_rfl

lemma diss_scale (x y : ℝ) {c : ℝ} (hc : 0 < c) :
    diss (c * x) (c * y) = ENNReal.ofReal c * diss x y := by
  by_cases h : x = y
  · subst y
    simp [diss]
  have h' : c * x ≠ c * y := fun e => h (mul_left_cancel₀ hc.ne' e)
  unfold diss
  rw [if_neg h', if_neg h]
  simp only [mul_eq_zero, hc.ne', false_or]
  by_cases hz : x = 0 ∨ y = 0
  · simp only [if_pos hz, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  · have hx : x ≠ 0 := fun hx => hz (Or.inl hx)
    have hy : y ≠ 0 := fun hy => hz (Or.inr hy)
    simp only [if_neg hz]
    rw [Real.log_mul hc.ne' hx, Real.log_mul hc.ne' hy,
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    ring

private lemma jumpPair_scale (f : Gas n → ℝ) {c : ℝ} (hc : 0 < c)
    (b : Profile) (γ s : ℝ) (i j : Idx n) :
    jumpPair b γ s (fun x => c * f x) i j =
      ENNReal.ofReal c * jumpPair b γ s f i j := by
  unfold jumpPair
  rw [← integral_scale]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_scale]
  refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [diss_scale _ _ hc, mul_left_comm _ (ENNReal.ofReal c)]

theorem jump_scale (f : Gas n → ℝ) {c : ℝ} (hc : 0 < c) (b : Profile) (γ s : ℝ) :
    raw (.jump b) γ s (fun x => c * f x) = ENNReal.ofReal c * raw (.jump b) γ s f := by
  simp only [raw, jumpPair_scale f hc, ← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  exact mul_left_comm _ _ _

end KacRelaxation.Soft
