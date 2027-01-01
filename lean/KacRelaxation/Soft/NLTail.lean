-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

private lemma nl_energy_integrable (f : V → ℝ) (hf : normed f) :
    Integrable (fun v => ‖v‖^2 * f v) := by
  by_contra h
  have he := hf.2.2.2
  rw [integral_undef h] at he
  norm_num at he

private lemma nl_high_integrable (f : V → ℝ) (hf : normed f) (L : ℝ) :
    Integrable (fun v => high L v * f v) := by
  have hs : MeasurableSet {v : V | L < ‖v‖^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine ((nl_energy_integrable f hf).indicator hs).congr ?_
  filter_upwards with v
  by_cases hv : L < ‖v‖^2 <;> simp [Set.indicator, high, hv]

theorem mean_high (f w : V → ℝ) (hf : normed f) (hw : hasMoment f w)
    {B L : ℝ} (h : ∀ v, high L v ≤ B * w v) :
    mean f (high L) ≤ B * mean f w := by
  unfold hasMoment at hw
  unfold mean
  rw [← integral_const_mul]
  refine integral_mono_ae (nl_high_integrable f hf L) (hw.const_mul B) ?_
  filter_upwards [hf.1.nonneg] with v hv
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h v) hv

private lemma nl_sq_le_one_add_power (v : V) {k : ℝ} (hk : 1 < k) :
    ‖v‖^2 ≤ 1 + power k v := by
  unfold power
  rcases le_total ‖v‖ 1 with hv | hv
  · calc
      ‖v‖^2 = ‖v‖ * ‖v‖ := sq _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ ≤ 1 := hv
      _ ≤ 1 + ‖v‖ ^ (2 * k) :=
        le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg v) _)
  · have hp : ‖v‖ ^ (2 : ℝ) ≤ ‖v‖ ^ (2 * k) :=
      Real.rpow_le_rpow_of_exponent_le hv (by linarith)
    rw [Real.rpow_two] at hp
    exact hp.trans (le_add_of_nonneg_left zero_le_one)

theorem mean_power_one (f : V → ℝ) (hf : normed f) {k : ℝ} (hk : 1 < k)
    (hw : hasMoment f (power k)) : 1 ≤ mean f (power k) := by
  unfold hasMoment at hw
  have hfi := density_integrable hf.1
  have hi : (∫ v, ‖v‖^2 * f v) ≤ ∫ v, f v + power k v * f v := by
    refine integral_mono_ae (nl_energy_integrable f hf) (hfi.add hw) ?_
    filter_upwards [hf.1.nonneg] with v hv
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (nl_sq_le_one_add_power v hk) hv
  rw [hf.2.2.2, integral_add hfi hw, hf.1.mass] at hi
  unfold mean
  linarith

theorem mean_exp_one (f : V → ℝ) (hf : normed f) {β a : ℝ} (ha : 0 < a)
    (hw : hasMoment f (expo β a)) : 1 ≤ mean f (expo β a) := by
  unfold hasMoment at hw
  unfold mean
  calc
    1 = ∫ v, f v := hf.1.mass.symm
    _ ≤ ∫ v, expo β a v * f v := by
      refine integral_mono_ae (density_integrable hf.1) hw ?_
      filter_upwards [hf.1.nonneg] with v hv
      have he : 1 ≤ expo β a v := by
        unfold expo
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg v) β))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hv

end KacRelaxation.Soft
