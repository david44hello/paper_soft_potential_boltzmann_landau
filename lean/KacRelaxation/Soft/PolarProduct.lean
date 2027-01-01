-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace KacRelaxation.Soft

variable {n : ℕ}

def sectionM (n : ℕ) (f : V → ℝ) (y : Frame) := ∫ x, sectionF f y x ∂πN n
def sectionD (f : V → ℝ) (y : Frame) (x : Gas n) :=
  (sectionM n f y)⁻¹ * sectionF f y x

end KacRelaxation.Soft
