-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ}

def fourEnergy (x : Gas n) (j : Idx n) :=
  tripleEnergy x + 3/4 * ‖x j - tripleMean x‖^2

/-- Density of conditional entropy with respect to the reference law. -/
def entropyField (f : Gas n → ℝ) (x : Gas n) :=
  let η := fun y : ℝ => y * log y
  ((πN n)[(fun v => η (f v)) | outsideTriple n]) x -
    η (((πN n)[f | outsideTriple n]) x)

end KacRelaxation
