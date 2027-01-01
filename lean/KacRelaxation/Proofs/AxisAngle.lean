-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.DensityLift
public import KacRelaxation.Proofs.ShellProjection

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

theorem axis_compact : CompactDensity axisMeasure := by
  let K := Metric.closedBall (0:V) π
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨volume,inferInstance,K,1 / (8 * π^2),hK,by positivity,?_⟩
  intro S hS
  rw [axisMeasure,withDensity_apply _ hS,← Measure.restrict_apply hS,← setLIntegral_const]
  apply setLIntegral_mono' hS
  intro v _
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (‖v‖ / 2)) 2

theorem rotation_law (h : AxisAngleFormula) : RotationLaw := by
  obtain ⟨J,hJ⟩ := h
  let _ := angle_probability
  have : IsProbabilityMeasure axisMeasure := by
    constructor
    simpa only [lintegral_const,one_mul,measure_univ] using hJ 0 (fun _ => 1) measurable_const
  obtain ⟨ρ,hρ,hc,hpush⟩ := lift_law skewMap J axis_compact
  refine ⟨ρ,hρ,?_,compactDensity_pi hc⟩
  intro v g hg
  have hm : Measurable (fun T : Op => g (NormedSpace.exp T v)) := by
    have he : Continuous (NormedSpace.exp : Op → Op) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (show AnalyticAt ℝ (NormedSpace.exp : Op → Op) t from NormedSpace.exp_analytic t).continuousAt)
    exact hg.comp (he.clm_apply continuous_const).measurable
  let T : V →ₗ[ℝ] Op := (LinearMap.range skewMap).subtype.comp J.toLinearMap
  have hj : Measurable (fun w => (J w : Op)) := T.continuous_of_finiteDimensional.measurable
  have hf : Measurable skewMap := skewMap.continuous_of_finiteDimensional.measurable
  change (∫⁻ A, g (NormedSpace.exp (skewMap A) v) ∂ρ) = _
  rw [← lintegral_map hm hf,hpush,lintegral_map hm hj]
  exact hJ v g hg

theorem local_smoothing (interval : IntervalSublevel) (cells : FiberCells)
    (angle : AxisAngleFormula) (n : ℕ) : LocalSmoothing n :=
  local_of_projections interval cells (shell_projection n) (rotation_law angle)

end Shell

end KacRelaxation
