-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {Ω : Type*} [MeasurableSpace Ω]

def smoothD (ε x y : ℝ) := (x-y) * (log (x+ε) - log (y+ε))

end KacRelaxation
