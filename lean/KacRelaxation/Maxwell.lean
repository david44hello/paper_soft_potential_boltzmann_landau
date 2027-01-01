-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

def maxwellPair (b : Kernel) (k : ℝ) (x y : V) :=
  ∫ u, rate 0 b x y u *
    ((‖post x y u‖ ^ (2*k) + ‖post x y (-u)‖ ^ (2*k)) -
       (‖x‖ ^ (2*k) + ‖y‖ ^ (2*k))) ∂angular

end KacRelaxation
