-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Fourth

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

/-- Unnormalized entropy relative to a probability measure. -/
def rawEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :=
  H μ f - (∫ v, f v ∂μ) * log (∫ v, f v ∂μ)

end KacRelaxation
