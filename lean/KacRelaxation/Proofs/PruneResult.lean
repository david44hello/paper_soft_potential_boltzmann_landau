-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneGas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def shellSet (n : ℕ) : Set (Gas n) := {x | energy x = 3 * Count n ∧ ∑ i, x i = 0}

end Shell

end KacRelaxation
