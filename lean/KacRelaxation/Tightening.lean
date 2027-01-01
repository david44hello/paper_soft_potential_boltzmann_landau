-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tightening

variable {Ω : Type*} [MeasurableSpace Ω]

structure Part (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  bdd : Bdd μ f

def eta (x : ℝ) := x * log x - x + 1

end KacRelaxation.Tightening
