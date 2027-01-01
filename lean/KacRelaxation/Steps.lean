-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Entropy and production inequality on an interval. -/
def Dissipates (u : ℝ → ℝ) (d : ℝ → ℝ≥0∞) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t →
    ENNReal.ofReal (u t) + (∫⁻ r in Icc s t, d r) ≤ ENNReal.ofReal (u s)

end KacRelaxation
