-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter Topology
open scoped ENNReal

namespace KacRelaxation

/-- Weighted conditional entropy of the first three velocities, for N ≥ 4. -/
def tripleCost {n : ℕ} (γ : ℝ) (F : Gas n → ℝ) :=
  ∫ v, (1 + tripleEnergy v) ^ (γ/2) * F v * log (F v / (πN n)[F | outsideTriple n] v) ∂πN n

def WeightedTriples : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ F : Gas n → ℝ, Density (πN n) F →
    Symmetric (πN n) F → Bdd (πN n) F → h (πN n) F ≤ C * tripleCost 2 F

end KacRelaxation
