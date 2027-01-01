-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Triples

variable {n : ℕ}

def drift (x : Gas n) : ℝ := 12 - 2 * (1 - 1 / Count n) * tripleEnergy x

def relative (F G : Curve n) := F * (logarithm F - logarithm G)

def info (C : Calculus n) (f : Field n) :=
  ∫ x, f x * energy (logGrad C f x) ∂πN n

def costDerivative (C : Calculus n) (f g : Field n) :=
  cost f g drift - ∫ x, weight x * excess C f g x ∂πN n

end KacRelaxation.Triples
