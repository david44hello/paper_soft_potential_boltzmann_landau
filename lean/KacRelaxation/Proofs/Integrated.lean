-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem diss_monotone {u : ℝ → ℝ} {d : ℝ → ℝ≥0∞} (hs : Dissipates u d)
    (hn : ∀ t, 0 ≤ t → 0 ≤ u t) (s t : ℝ) (h₀ : 0 ≤ s) (hst : s ≤ t) :
    u t ≤ u s := by
  apply (ENNReal.ofReal_le_ofReal_iff (hn s h₀)).mp
  calc
    ENNReal.ofReal (u t) = ENNReal.ofReal (u t) + 0 := (add_zero _).symm
    _ ≤ ENNReal.ofReal (u t) + (∫⁻ r in Icc s t, d r) :=
      add_le_add le_rfl bot_le
    _ ≤ ENNReal.ofReal (u s) := hs s t h₀ hst

theorem diss_step {u : ℝ → ℝ} {d : ℝ → ℝ≥0∞} (hs : Dissipates u d)
    (hn : ∀ t, 0 ≤ t → 0 ≤ u t) (s t : ℝ) (h₀ : 0 ≤ s) (hst : s ≤ t)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ r ∈ Icc s t, ENNReal.ofReal a ≤ d r) :
    u t + (t-s)*a ≤ u s := by
  have hi : (∫⁻ _r in Icc s t, ENNReal.ofReal a) ≤
      ∫⁻ r in Icc s t, d r := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hbound r hr
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc] at hi
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  apply (ENNReal.ofReal_le_ofReal_iff (hn s h₀)).mp
  rw [ENNReal.ofReal_add (hn t (h₀.trans hst)) (mul_nonneg hts ha),
    ENNReal.ofReal_mul hts, mul_comm (ENNReal.ofReal (t - s))]
  exact (add_le_add le_rfl hi).trans (hs s t h₀ hst)

end KacRelaxation
