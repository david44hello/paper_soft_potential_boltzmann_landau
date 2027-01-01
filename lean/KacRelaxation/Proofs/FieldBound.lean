-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.FourShell
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {f : Gas n → ℝ}

lemma outside_le (n : ℕ) : outsideTriple n ≤ (inferInstance : MeasurableSpace (Gas n)) := by
  unfold outsideTriple
  exact Measurable.comap_le (by fun_prop)

end KacRelaxation
