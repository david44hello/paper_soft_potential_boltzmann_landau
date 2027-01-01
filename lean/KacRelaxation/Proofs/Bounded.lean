-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Part.integrable {f : Ω → ℝ} (hf : Part μ f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.bdd
  refine (integrable_const (μ := μ) B).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [hf.nonneg, hB] with x hx hxB
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact hxB

theorem Part.comp {f : Ω → ℝ} (hf : Part μ f) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    Integrable (fun x => g (f x)) μ := by
  obtain ⟨B, hB⟩ := hf.bdd
  have hgc : ContinuousOn g (Icc (0 : ℝ) B) :=
    hg.mono (fun _ hx => hx.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hmax : Continuous (fun t : ℝ => max t 0) :=
    continuous_id.max continuous_const
  have hcont : Continuous (fun t : ℝ => g (max t 0)) :=
    hg.comp_continuous hmax (fun t => le_max_right t 0)
  have hi : Integrable (fun x => g (max (f x) 0)) μ := by
    refine (integrable_const (μ := μ) C).mono'
      (hcont.measurable.comp hf.meas).aestronglyMeasurable ?_
    filter_upwards [hf.nonneg, hB] with x hx hxB
    change ‖g (max (f x) 0)‖ ≤ C
    rw [max_eq_left hx]
    exact hC (f x) ⟨hx, hxB⟩
  apply hi.congr
  filter_upwards [hf.nonneg] with x hx
  exact congrArg g (max_eq_left hx)

end Tightening

end KacRelaxation
