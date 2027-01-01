-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

def thermalDiscrepancy (f : V → ℝ) (v : V) :=
  exp (‖v‖^2/4) * |f v - gaussian v|

theorem discrepancy_limit {p : ℕ → V → ℝ} {C : ℝ} (hC : 0 < C)
    (hG : Integrable (fun v : V => exp (-‖v‖^2/12)))
    (hm : ∀ᶠ n in atTop, Measurable (p n))
    (hd : ∀ᶠ n in atTop, ∀ v, 0 ≤ p n v ∧ p n v ≤ C * exp (-‖v‖^2/3))
    (hc : ∀ v, Tendsto (fun n => p n v) atTop (𝓝 (gaussian v))) :
    (∀ᶠ n in atTop, Integrable (thermalDiscrepancy (p n))) ∧
    Tendsto (fun n => ∫ v, thermalDiscrepancy (p n) v) atTop (𝓝 0) := by
  have hg : ∀ v : V, 0 ≤ gaussian v ∧ gaussian v ≤ C * exp (-‖v‖^2/3) := by
    intro v
    constructor
    · exact ge_of_tendsto (hc v) (hd.mono fun n hn => (hn v).1)
    · exact le_of_tendsto (hc v) (hd.mono fun n hn => (hn v).2)
  let B : V → ℝ := fun v => 2 * C * exp (-‖v‖^2/12)
  have hB : Integrable B := hG.const_mul (2 * C)
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (thermalDiscrepancy (p n)) volume := by
    filter_upwards [hm] with n hn
    apply Measurable.aestronglyMeasurable
    unfold thermalDiscrepancy gaussian
    simp only [← Real.norm_eq_abs]
    fun_prop
  have hbound : ∀ᶠ n in atTop,
      ∀ᵐ v ∂volume, ‖thermalDiscrepancy (p n) v‖ ≤ B v := by
    filter_upwards [hd] with n hn
    refine ae_of_all _ fun v => ?_
    have hp := hn v
    have hgv := hg v
    have hpos : 0 < C * exp (-‖v‖^2/3) :=
      mul_pos hC (Real.exp_pos _)
    have hdiff : |p n v - gaussian v| ≤ 2 * C * exp (-‖v‖^2/3) := by
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hgv.1, hgv.2]
    rw [thermalDiscrepancy, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    calc
      _ ≤ exp (‖v‖^2/4) * (2 * C * exp (-‖v‖^2/3)) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = 2 * C * (exp (‖v‖^2/4) * exp (-‖v‖^2/3)) := by ring
      _ = B v := by
        dsimp [B]
        rw [← Real.exp_add,
          show ‖v‖^2/4 + -‖v‖^2/3 = -‖v‖^2/12 by ring]
  constructor
  · filter_upwards [hmeas, hbound] with n hn hb
    exact hB.mono' hn hb
  · have hconv : Tendsto (fun n => ∫ v, thermalDiscrepancy (p n) v)
        atTop (𝓝 (∫ _ : V, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB ?_
      refine ae_of_all _ fun v => ?_
      have hsub : Tendsto (fun n => p n v - gaussian v) atTop
          (𝓝 (gaussian v - gaussian v)) :=
        (hc v).sub tendsto_const_nhds
      simpa only [thermalDiscrepancy, Real.norm_eq_abs, sub_self, abs_zero, mul_zero]
        using hsub.norm.const_mul (exp (‖v‖^2/4))
    simpa only [integral_zero] using hconv

end KacRelaxation.Soft
